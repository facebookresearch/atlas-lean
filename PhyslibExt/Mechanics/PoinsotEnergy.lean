/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Mechanics.PoinsotPolhode
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy levels of the Poinsot polhode

## i. Overview

On the momentum sphere the energy is a weighted sum of squared coordinates. Comparing
these weights gives sharp bounds. Interpolating the squared coordinates in the plane
of the two extreme axes realizes every intermediate value, even for equal moments.

## ii. Key results

- `momentum_coordinates` and `momentumEnergy_eq` relate the two sets of coordinates.
- `momentumPolhode_nonempty_iff` and `momentumPolhode_endpoints` describe the possible
  energies and all cases of equality, without a simple spectrum assumption.
- `critical_momentumPolhode` identifies the two critical sections, their intersection
  and the stationary points on the critical level when the moments are distinct.

## iii. References

These calculations use the definitions of `PhyslibExt.Mechanics.PoinsotPolhode`.
-/

@[expose] public section

open scoped Matrix

namespace Mechanics.Poinsot

variable {J L : Fin 3 → ℝ} {a b c r T : ℝ}

/-- For positive principal moments `J`, the momentum energy of `L` is half the quadratic
form of the inverse diagonal inertia matrix evaluated at `L`. -/
theorem momentumEnergy_eq (h : ∀ i, 0 < J i) (L : Fin 3 → ℝ) :
    momentumEnergy J L = (L ⬝ᵥ ((Matrix.diagonal J)⁻¹ *ᵥ L)) / 2 := by
  have inv : (Matrix.diagonal J)⁻¹ = Matrix.diagonal (fun i => (J i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    simpa only [mul_inv_cancel₀ (h _).ne'] using
      (Matrix.diagonal_one (n := Fin 3) (α := ℝ))
  rw [inv, momentumEnergy, dotProduct]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal, div_eq_mul_inv]
  ring

private lemma moments (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (i : Fin 3) :
    0 < ![a, b, c] i ∧ a ≤ ![a, b, c] i ∧ ![a, b, c] i ≤ c := by
  fin_cases i <;> norm_num <;> constructor <;> first | constructor <;> linarith | linarith

private lemma squares (L : Fin 3 → ℝ) :
    L ⬝ᵥ L = L 0 ^ 2 + L 1 ^ 2 + L 2 ^ 2 := by
  rw [Matrix.vec3_dotProduct]
  ring

private lemma inLevel : L ∈ momentumPolhode ![a, b, c] r T ↔
    L ⬝ᵥ L = r ^ 2 ∧ L 0 ^ 2 / a + L 1 ^ 2 / b + L 2 ^ 2 / c = 2 * T := by
  simp [momentumPolhode, momentumSphere, energyEllipsoid, Fin.sum_univ_three]

/-- For `0 < a ≤ b ≤ c`, the momentum components are the products of the principal
moments and angular velocities. Energy equals both momentum formulas, and energy and
squared momentum are nonnegative, with the latter the sum of squared components. -/
theorem momentum_coordinates (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (ω : Fin 3 → ℝ) :
    let I := ![a, b, c]
    momentum I ω = ![a * ω 0, b * ω 1, c * ω 2] ∧
    energy I ω = momentumEnergy I (momentum I ω) ∧
    energy I ω = ((momentum I ω) ⬝ᵥ ((Matrix.diagonal I)⁻¹ *ᵥ momentum I ω)) / 2 ∧
    0 ≤ energy I ω ∧ 0 ≤ (momentum I ω) ⬝ᵥ momentum I ω ∧
    (momentum I ω) ⬝ᵥ momentum I ω = a ^ 2 * ω 0 ^ 2 + b ^ 2 * ω 1 ^ 2 + c ^ 2 * ω 2 ^ 2 := by
  intro I
  have pos (i : Fin 3) : 0 < I i := (moments ha hab hbc i).1
  have coord : momentum I ω = ![a * ω 0, b * ω 1, c * ω 2] := by
    funext i
    fin_cases i <;> simp [momentum, Matrix.mulVec_diagonal, I]
  have eq : energy I ω = momentumEnergy I (momentum I ω) := by
    unfold energy momentumEnergy dotProduct
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [momentum, Matrix.mulVec_diagonal]
    have hi := pos i
    field_simp
  refine ⟨coord, eq, eq.trans (momentumEnergy_eq pos _), ?_, ?_, ?_⟩
  · rw [eq, momentumEnergy]
    exact div_nonneg (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (pos i).le)
      (by norm_num)
  · rw [squares]
    positivity
  · rw [squares, coord]
    simp [mul_pow]

open Time in
/-- For a rigid body centered at the origin with diagonal inertia `J` and `C²` orientation
on an open preconnected time domain, the torque-free Euler equations imply conservation
of rotational energy and squared momentum there. Derived from `conserved_of_euler`. -/
theorem momentum_conserved (M : RigidBodyMotion 3) (U : Set Time)
    (hU : IsOpen U) (hconn : IsPreconnected U)
    (hR : ∀ i j, ContDiffOn ℝ 2 (fun t => (M.orientation t).1 i j) U)
    (hc : M.centerOfMass = 0) (hJ : M.inertiaTensorAbout M.centerOfMass = Matrix.diagonal J)
    (he : ∀ t ∈ U, Matrix.diagonal J *ᵥ ∂ₜ M.bodyAngularVelocity t +
      M.bodyAngularVelocity t ⨯₃ momentum J (M.bodyAngularVelocity t) = 0)
    (s : Time) (hs : s ∈ U) (t : Time) (ht : t ∈ U) :
    energy J (M.bodyAngularVelocity s) = energy J (M.bodyAngularVelocity t) ∧
    momentum J (M.bodyAngularVelocity s) ⬝ᵥ momentum J (M.bodyAngularVelocity s) =
      momentum J (M.bodyAngularVelocity t) ⬝ᵥ momentum J (M.bodyAngularVelocity t) := by
  have h := conserved_of_euler M U hU hconn hR hc (by rw [hJ]; exact he) s t hs ht
  rw [hJ] at h
  have i : M.inertiaTensor = Matrix.diagonal J := by
    rw [hc, RigidBody.inertiaTensorAbout_zero] at hJ
    exact hJ
  have eq (ω : Fin 3 → ℝ) : M.rotationalKineticEnergy ω = energy J ω := by
    rw [RigidBody.rotationalKineticEnergy, i, energy, momentum]
    ring
  exact ⟨(eq _).symm.trans (h.1.trans (eq _)), h.2⟩

private lemma fixedWeight (h : L ∈ momentumPolhode J r T) (k : ℝ) :
    ∑ i, L i ^ 2 / k = r ^ 2 / k := by
  have hh : L ⬝ᵥ L = r ^ 2 := h.1
  rw [← hh, dotProduct, div_eq_mul_inv, Finset.sum_mul]
  simp only [sq, div_eq_mul_inv]

private lemma bounds (h : L ∈ momentumPolhode ![a, b, c] r T)
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    r ^ 2 / (2 * c) ≤ T ∧ T ≤ r ^ 2 / (2 * a) := by
  have info := moments ha hab hbc
  have E : ∑ i, L i ^ 2 / ![a, b, c] i = 2 * T := h.2
  have lo : ∑ i, L i ^ 2 / c ≤ ∑ i, L i ^ 2 / ![a, b, c] i :=
    Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_left (sq_nonneg _) (info i).1 (info i).2.2
  have hi : ∑ i, L i ^ 2 / ![a, b, c] i ≤ ∑ i, L i ^ 2 / a :=
    Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_left (sq_nonneg _) ha (info i).2.1
  rw [fixedWeight h, E] at lo
  rw [fixedWeight h, E] at hi
  rw [mul_comm 2 c, mul_comm 2 a, ← div_div, ← div_div]
  constructor <;> linarith

/-- For `0 < a ≤ b ≤ c` the sphere of squared momentum `r²` and the energy ellipsoid at `T`
intersect exactly when `r²/(2c) ≤ T ≤ r²/(2a)`, including repeated moments and `r = 0`. -/
theorem momentumPolhode_nonempty_iff (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    (momentumPolhode ![a, b, c] r T).Nonempty ↔
      r ^ 2 / (2 * c) ≤ T ∧ T ≤ r ^ 2 / (2 * a) := by
  constructor
  · rintro ⟨L, h⟩
    exact bounds h ha hab hbc
  · rintro ⟨lo, hi⟩
    let F := fun x : ℝ => x / a + (r ^ 2 - x) / c
    have hc : Continuous F := by unfold F; fun_prop
    have hT : 2 * T ∈ Set.Icc (F 0) (F (r ^ 2)) := by
      rw [mul_comm 2 c, ← div_div] at lo
      rw [mul_comm 2 a, ← div_div] at hi
      simp only [Set.mem_Icc, F, zero_div, zero_add, sub_zero, sub_self, add_zero]
      constructor <;> linarith
    obtain ⟨x, hx, hxT⟩ := intermediate_value_Icc (sq_nonneg r) hc.continuousOn hT
    refine ⟨![Real.sqrt x, 0, Real.sqrt (r ^ 2 - x)], inLevel.mpr ?_⟩
    rw [squares]
    simpa [Real.sq_sqrt hx.1, Real.sq_sqrt (sub_nonneg.mpr hx.2), F] using
      And.intro (show x + (r ^ 2 - x) = r ^ 2 by ring) hxT

private lemma componentEq {k : ℝ} (h : ∀ i, 0 < J i) (hk : 0 < k) :
    (∀ i ∈ Finset.univ, L i ^ 2 / J i = L i ^ 2 / k) ↔
      L ∈ Module.End.eigenspace (Matrix.toLin' (Matrix.diagonal J)) k := by
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, funext_iff]
  simp only [Finset.mem_univ, forall_const, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  apply forall_congr'
  intro i
  rw [div_eq_div_iff (h i).ne' hk.ne', mul_eq_mul_left_iff, mul_eq_mul_right_iff,
    sq_eq_zero_iff, eq_comm (a := k)]

/-- For `0 < a ≤ b ≤ c` and momentum `L` on the level `(r, T)`, equality with the lower
energy bound `r²/(2c)` is equivalent to membership in the `c`-eigenspace of the diagonal
inertia. Equality with `r²/(2a)` is equivalent to membership in its `a`-eigenspace. -/
theorem momentumPolhode_endpoints (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (h : L ∈ momentumPolhode ![a, b, c] r T) :
    (T = r ^ 2 / (2 * c) ↔
      L ∈ Module.End.eigenspace (Matrix.toLin' (Matrix.diagonal ![a, b, c])) c) ∧
    (T = r ^ 2 / (2 * a) ↔
      L ∈ Module.End.eigenspace (Matrix.toLin' (Matrix.diagonal ![a, b, c])) a) := by
  have info := moments ha hab hbc
  have pos (i : Fin 3) := (info i).1
  have E : ∑ i, L i ^ 2 / ![a, b, c] i = 2 * T := h.2
  have lo (i : Fin 3) (_ : i ∈ Finset.univ) : L i ^ 2 / c ≤ L i ^ 2 / ![a, b, c] i :=
    div_le_div_of_nonneg_left (sq_nonneg _) (info i).1 (info i).2.2
  have hi (i : Fin 3) (_ : i ∈ Finset.univ) : L i ^ 2 / ![a, b, c] i ≤ L i ^ 2 / a :=
    div_le_div_of_nonneg_left (sq_nonneg _) ha (info i).2.1
  constructor
  · rw [← componentEq pos (ha.trans_le (hab.trans hbc)), mul_comm 2 c, ← div_div]
    simp_rw [eq_comm (a := _ / ![a, b, c] _)]
    rw [← Finset.sum_eq_sum_iff_of_le lo, fixedWeight h, E]
    constructor <;> intro e <;> linarith
  · rw [← componentEq pos ha, ← Finset.sum_eq_sum_iff_of_le hi, fixedWeight h, E,
      mul_comm 2 a, ← div_div]
    constructor <;> intro e <;> linarith

/-- For moments `0 < a ≤ b ≤ c`, angular velocities on the Poinsot polhode give sums
of squared components weighted by squared moments and moments equal to `r²` and `2T`,
respectively, and conversely. In momentum coordinates the weights are one and the
reciprocal moments. -/
theorem poinsotPolhode_coordinates (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (r T : ℝ) :
    poinsotPolhode ![a, b, c] r T =
      {ω | a ^ 2 * ω 0 ^ 2 + b ^ 2 * ω 1 ^ 2 + c ^ 2 * ω 2 ^ 2 = r ^ 2 ∧
        a * ω 0 ^ 2 + b * ω 1 ^ 2 + c * ω 2 ^ 2 = 2 * T} ∧
    ∀ L, L ∈ momentumPolhode ![a, b, c] r T ↔
      L ⬝ᵥ L = r ^ 2 ∧ L 0 ^ 2 / a + L 1 ^ 2 / b + L 2 ^ 2 / c = 2 * T := by
  refine ⟨?_, fun _ => inLevel⟩
  ext ω
  obtain ⟨co, _, _, _, _, norm⟩ := momentum_coordinates ha hab hbc ω
  rw [poinsotPolhode, Set.mem_preimage, inLevel, norm, co, Set.mem_ofPred_eq]
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  have cancel (x y : ℝ) (h : 0 < x) : (x * y) ^ 2 / x = x * y ^ 2 := by field_simp
  simp [cancel a _ ha, cancel b _ hb, cancel c _ hc]

private lemma axisPair (r : ℝ) (L : Fin 3 → ℝ) :
    (L = ![0, r, 0] ∨ L = ![0, -r, 0]) ↔ L ⬝ᵥ L = r ^ 2 ∧ L 0 = 0 ∧ L 2 = 0 := by
  constructor
  · rintro (rfl | rfl) <;> simp [sq]
  · rintro ⟨h, e, f⟩
    rw [squares, e, f] at h
    have m : L 1 ^ 2 = r ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp m with h' | h'
    · left; funext i; fin_cases i <;> simp [e, h', f]
    · right; funext i; fin_cases i <;> simp [e, h', f]

/-- For `0 < a < b < c` the momentum polhode at `r²/(2b)` is the union of the two
separatrix sections. Their intersection consists of `(0, ±r, 0)`, exactly the zeros
of the Euler vector field on this level. -/
theorem critical_momentumPolhode (ha : 0 < a) (hab : a < b) (hbc : b < c) (r : ℝ) :
    let I := ![a, b, c]
    let P := momentumPolhode I r (r ^ 2 / (2 * b))
    P = separatrix I r 0 ∪ separatrix I r 1 ∧
    separatrix I r 0 ∩ separatrix I r 1 = {![0, r, 0], ![0, -r, 0]} ∧
    ∀ L ∈ P, momentumField I L = 0 ↔ L = ![0, r, 0] ∨ L = ![0, -r, 0] := by
  intro I P
  have hb := ha.trans hab
  let A := Real.sqrt (1 / a - 1 / b)
  let B := Real.sqrt (1 / b - 1 / c)
  have ap := sub_pos.mpr (one_div_lt_one_div_of_lt ha hab)
  have bp := sub_pos.mpr (one_div_lt_one_div_of_lt hb hbc)
  have hA : 0 < A := Real.sqrt_pos.mpr ap
  have hB : 0 < B := Real.sqrt_pos.mpr bp
  have factor (L : Fin 3 → ℝ) (sphere : L ⬝ᵥ L = r ^ 2) :
      L ∈ P ↔ (A * L 0) ^ 2 = (B * L 2) ^ 2 := by
    unfold P I
    rw [inLevel, and_iff_right sphere, mul_pow, mul_pow, show A ^ 2 = _ from Real.sq_sqrt ap.le,
      show B ^ 2 = _ from Real.sq_sqrt bp.le, ← sphere, squares]
    simp only [div_eq_mul_inv, mul_inv_rev]
    constructor <;> intro h <;> linarith only [h]
  have sectionEq (L : Fin 3 → ℝ) (s : Fin 2) : L ∈ separatrix I r s ↔
      L ⬝ᵥ L = r ^ 2 ∧ A * L 0 = sign s * B * L 2 := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · ext L
    rw [Set.mem_union, sectionEq, sectionEq, ← and_or_left]
    by_cases sphere : L ⬝ᵥ L = r ^ 2
    · rw [factor L sphere, and_iff_right sphere, sq_eq_sq_iff_eq_or_eq_neg]
      simp [sign]
    · exact iff_of_false (fun h => sphere h.1) (fun h => sphere h.1)
  · ext L
    rw [Set.mem_inter_iff, sectionEq, sectionEq, Set.mem_insert_iff, Set.mem_singleton_iff,
      axisPair]
    simp only [sign, ite_true, one_mul, show (1 : Fin 2) ≠ 0 by decide, ite_false,
      neg_mul]
    constructor
    · rintro ⟨⟨hs, s⟩, _, t⟩
      refine ⟨hs, ?_, ?_⟩
      · exact (mul_eq_zero.mp (show A * L 0 = 0 by linarith only [s, t])).resolve_left hA.ne'
      · exact (mul_eq_zero.mp (show B * L 2 = 0 by linarith only [s, t])).resolve_left hB.ne'
    · rintro ⟨hs, x, z⟩
      simp [x, z, hs]
  · intro L hL
    constructor
    · intro hz
      have mid : L 2 * (L 0 / a) - L 0 * (L 2 / c) = 0 := by
        simpa [momentumField, cross_apply, I] using congrFun hz 1
      have prod : L 0 * L 2 = 0 := by
        have h : L 0 * L 2 * (1 / a - 1 / c) = 0 := by
          rw [← mid]
          ring
        exact (mul_eq_zero.mp h).resolve_right (sub_pos.mpr
          (one_div_lt_one_div_of_lt ha (hab.trans hbc))).ne'
      have e := (factor L hL.1).mp hL
      apply (axisPair r L).mpr
      rcases mul_eq_zero.mp prod with x | z
      · rw [x, mul_zero, zero_pow (by decide : 2 ≠ 0)] at e
        exact ⟨hL.1, x, (mul_eq_zero.mp (sq_eq_zero_iff.mp e.symm)).resolve_left hB.ne'⟩
      · rw [z, mul_zero, zero_pow (by decide : 2 ≠ 0)] at e
        exact ⟨hL.1, (mul_eq_zero.mp (sq_eq_zero_iff.mp e)).resolve_left hA.ne', z⟩
    · rintro (rfl | rfl) <;> funext i <;> fin_cases i <;> simp [momentumField, cross_apply]

end Mechanics.Poinsot
