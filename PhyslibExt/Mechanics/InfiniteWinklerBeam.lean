/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinite beam on a Winkler foundation

## i. Overview

On either side of a signed point load the displacement satisfies the homogeneous
Euler–Bernoulli equation with a linear elastic foundation. Both half-lines are
parameterized by the outward distance from the load. The orientation of the odd
derivatives on the left is therefore reversed when imposing the interface conditions.

## ii. Key results

- `Mechanics.WinklerBeam.deflection`: the decaying point-load profile.
- `Mechanics.WinklerBeam.IsPointLoadSolution`: the half-line equations, decay and interface data.
- `Mechanics.WinklerBeam.existsUnique_pointLoadSolution`: existence and uniqueness for `EI, k > 0`.
- `Mechanics.WinklerBeam.hasDerivAt_deflection_zero` and
  `Mechanics.WinklerBeam.ei_mul_iteratedDerivWithin_three_deflection_zero`: the interface slope
  and right third derivative.

## iii. Table of contents

- A. The displacement and its interface conditions.
- B. Explicit modes for the homogeneous half-line equation.
- C. Verification of the point-load profile.
- D. Uniqueness from the initial jets and decay.
- E. Scalar derivatives and the signed shear jump.

## iv. References

- Q. P. Sun, *Elastic foundations*, Chapter 4, §§4.2–4.3 (HKUST lecture notes).
  The interface convention is `EI * (w'''(0+) - w'''(0-)) = P`.
-/

@[expose] public noncomputable section

namespace Mechanics.WinklerBeam

open Filter Set
open scoped Topology

/-! ## A. The displacement and its interface conditions -/

/-- The inverse length scale `β = (k / (4 * EI)) ^ (1 / 4)` of a beam with bending stiffness
`EI` and foundation modulus `k`. -/
def decayRate (EI k : ℝ) : ℝ := (k / (4 * EI)) ^ (1 / 4 : ℝ)

/-- The displacement at position `x` under a signed concentrated force `P` is
`(P * β / (2 * k)) * exp (-β * |x|) * (cos (β * |x|) + sin (β * |x|))`,
where `β = decayRate EI k`. -/
def deflection (EI k P x : ℝ) : ℝ :=
  let β := decayRate EI k
  P * β / (2 * k) * (Real.exp (-β * |x|) * (Real.cos (β * |x|) + Real.sin (β * |x|)))

/-- The coordinates of `u` are the displacement and its first three outward derivatives.
At each `x ≥ 0`, its derivative within `[0, ∞)` is `(u₁, u₂, u₃, -(k / EI) * u₀)`,
with each component evaluated at `x`. This includes the one-sided derivative at zero. -/
def IsHalfLineJet (EI k : ℝ) (u : ℝ → Fin 4 → ℝ) : Prop :=
  ∀ x ∈ Ici (0 : ℝ),
    HasDerivWithinAt u ![u x 1, u x 2, u x 3, -(k / EI) * u x 0] (Ici 0) x

/-- A point-load solution `w` admits right and left outward jets `u` and `v`. For every `x ≥ 0`,
`u x 0 = w x` and `v x 0 = w (-x)`, with both displacements tending to zero at infinity.
At the load, the conditions are `u 0 1 + v 0 1 = 0`, `u 0 2 = v 0 2`, and
`EI * (u 0 3 + v 0 3) = P`. The left jet is reflected, so the sums of odd components give the
slope-matching condition and the right-minus-left jump in physical coordinates. -/
def IsPointLoadSolution (EI k P : ℝ) (w : ℝ → ℝ) : Prop :=
  ∃ u v : ℝ → Fin 4 → ℝ,
    IsHalfLineJet EI k u ∧ IsHalfLineJet EI k v ∧
    (∀ x ∈ Ici (0 : ℝ), u x 0 = w x ∧ v x 0 = w (-x)) ∧
    Tendsto (fun x ↦ u x 0) atTop (𝓝 0) ∧ Tendsto (fun x ↦ v x 0) atTop (𝓝 0) ∧
    u 0 1 + v 0 1 = 0 ∧ u 0 2 = v 0 2 ∧ EI * (u 0 3 + v 0 3) = P

private lemma decayRate_pos {EI k : ℝ} (hEI : 0 < EI) (hk : 0 < k) :
    0 < decayRate EI k := by
  unfold decayRate
  positivity

private lemma decayRate_pow_four {EI k : ℝ} (hEI : 0 < EI) (hk : 0 < k) :
    decayRate EI k ^ 4 = k / (4 * EI) := by
  unfold decayRate
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ k / (4 * EI))]
  norm_num

/-! ## B. Explicit modes for the homogeneous half-line equation -/

/-- An exponential mode with cosine and sine amplitudes in the real coefficient pair `c`. -/
private def mode (β s : ℝ) (c : ℝ × ℝ) (x : ℝ) : ℝ :=
  Real.exp ((s * β) * x) * (c.1 * Real.cos (β * x) + c.2 * Real.sin (β * x))

/-- The coefficient pair obtained by differentiating the exponential mode once. -/
private def nextCoeff (β s : ℝ) (c : ℝ × ℝ) : ℝ × ℝ :=
  (β * (s * c.1 + c.2), β * (s * c.2 - c.1))

private lemma hasDerivAt_mode (β s : ℝ) (c : ℝ × ℝ) (x : ℝ) :
    HasDerivAt (mode β s c) (mode β s (nextCoeff β s c) x) x := by
  have hx (a : ℝ) : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have he := (Real.hasDerivAt_exp ((s * β) * x)).comp x (hx (s * β))
  have hc := (Real.hasDerivAt_cos (β * x)).comp x (hx β)
  have hs := (Real.hasDerivAt_sin (β * x)).comp x (hx β)
  convert he.mul ((hc.const_mul c.1).add (hs.const_mul c.2)) using 1
  · rfl
  · change (mode β s (nextCoeff β s c) x) =
      Real.exp (s * β * x) * (s * β) *
        (c.1 * Real.cos (β * x) + c.2 * Real.sin (β * x)) +
      Real.exp (s * β * x) *
        (c.1 * (-Real.sin (β * x) * β) + c.2 * (Real.cos (β * x) * β))
    unfold mode nextCoeff
    ring

private lemma nextCoeff_four (β s : ℝ) (c : ℝ × ℝ) (hs : s = -1 ∨ s = 1) :
    (nextCoeff β s)^[4] c = (-4 * β ^ 4 * c.1, -4 * β ^ 4 * c.2) := by
  rcases hs with rfl | rfl <;>
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nextCoeff] <;>
    congr 1 <;> ring

/-- The mode and its first three outward derivatives, as a function of distance. -/
private def modeJet (β s : ℝ) (c : ℝ × ℝ) (x : ℝ) : Fin 4 → ℝ :=
  fun j ↦ mode β s ((nextCoeff β s)^[j.val] c) x

/-- The first-order vector field for the beam's fourth-order homogeneous equation. -/
private def jetField (β : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![u 1, u 2, u 3, (-4 * β ^ 4) * u 0]

private lemma hasDerivAt_modeJet (β s : ℝ) (c : ℝ × ℝ) (x : ℝ) (hs : s = -1 ∨ s = 1) :
    HasDerivAt (modeJet β s c) (jetField β (modeJet β s c x)) x := by
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · simpa [modeJet, jetField, Function.iterate_succ_apply'] using hasDerivAt_mode β s c x
  · simpa [modeJet, jetField, Function.iterate_succ_apply'] using
      hasDerivAt_mode β s (nextCoeff β s c) x
  · simpa [modeJet, jetField, Function.iterate_succ_apply'] using
      hasDerivAt_mode β s ((nextCoeff β s)^[2] c) x
  · have he := nextCoeff_four β s c hs
    rw [Function.iterate_succ_apply'] at he
    change HasDerivAt (mode β s ((nextCoeff β s)^[3] c))
      ((-4 * β ^ 4) * mode β s c x) x
    convert hasDerivAt_mode β s ((nextCoeff β s)^[3] c) x using 1
    rw [he]
    unfold mode
    ring

/-- The continuous linear map giving the homogeneous jet field. -/
private def jetMap (β : ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi
    ![ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 2, ContinuousLinearMap.proj 3,
      (-4 * β ^ 4) • ContinuousLinearMap.proj 0]

private lemma jetMap_apply (β : ℝ) (u : Fin 4 → ℝ) : jetMap β u = jetField β u := by
  funext j
  fin_cases j <;> rfl

private lemma modeJet_zero (β s : ℝ) (c : ℝ × ℝ) :
    modeJet β s c 0 = ![c.1, β * (s * c.1 + c.2),
      β ^ 2 * ((s ^ 2 - 1) * c.1 + 2 * s * c.2),
      β ^ 3 * ((s ^ 3 - 3 * s) * c.1 + (3 * s ^ 2 - 1) * c.2)] := by
  funext j
  fin_cases j <;> norm_num [modeJet, mode, nextCoeff, Function.iterate_succ_apply'] <;> ring

private lemma tendsto_exp_neg_mul {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ ↦ Real.exp (-β * x)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hβ)).2 tendsto_id)

private lemma abs_sinusoid_le (c : ℝ × ℝ) (t : ℝ) :
    |c.1 * Real.cos t + c.2 * Real.sin t| ≤ |c.1| + |c.2| := by
  calc
    _ ≤ |c.1 * Real.cos t| + |c.2 * Real.sin t| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))

private lemma mode_decay {β : ℝ} (hβ : 0 < β) (c : ℝ × ℝ) :
    Tendsto (mode β (-1) c) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun _ ↦ abs_nonneg _) _
    (show Tendsto (fun x ↦ Real.exp (-β * x) * (|c.1| + |c.2|)) atTop (𝓝 0) by
      simpa only [zero_mul] using (tendsto_exp_neg_mul hβ).mul_const (|c.1| + |c.2|))
  intro x
  rw [mode, neg_one_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (abs_sinusoid_le c _) (Real.exp_pos _).le

private lemma jetField_eq {EI k : ℝ} (hEI : 0 < EI) (hk : 0 < k) (u : Fin 4 → ℝ) :
    jetField (decayRate EI k) u = ![u 1, u 2, u 3, -(k / EI) * u 0] := by
  have h : -4 * decayRate EI k ^ 4 = -(k / EI) := by
    rw [decayRate_pow_four hEI hk]
    ring
  rw [jetField, h]

/-! ## C. Verification of the point-load profile -/

private lemma deflection_eq_mode {EI k P x : ℝ} (hx : 0 ≤ x) :
    deflection EI k P x = mode (decayRate EI k) (-1)
      (P * decayRate EI k / (2 * k), P * decayRate EI k / (2 * k)) x := by
  simp only [deflection, mode, abs_of_nonneg hx, neg_one_mul]
  ring

/-- The displacement profile is even, including when the signed load is negative. -/
lemma deflection_neg (EI k P x : ℝ) : deflection EI k P (-x) = deflection EI k P x := by
  simp only [deflection, abs_neg]

/-- For `EI > 0` and `k > 0`, `β = decayRate EI k` and `a = P * β / (2 * k)` satisfy
`8 * EI * β ^ 3 * a = P`. -/
private lemma decayRate_shear_eq {EI k : ℝ} (hEI : 0 < EI) (hk : 0 < k) (P : ℝ) :
    8 * EI * decayRate EI k ^ 3 * (P * decayRate EI k / (2 * k)) = P := by
  calc
    _ = (4 * EI * decayRate EI k ^ 4) * P / k := by ring
    _ = P := by rw [decayRate_pow_four hEI hk]; field_simp [hEI.ne', hk.ne']

/-- For `EI > 0` and `k > 0`, the decaying mode jet with rate `decayRate EI k` and any coefficient
pair `c` is a half-line jet. -/
private lemma isHalfLineJet_modeJet_neg {EI k : ℝ} (hEI : 0 < EI) (hk : 0 < k) (c : ℝ × ℝ) :
    IsHalfLineJet EI k (modeJet (decayRate EI k) (-1) c) := by
  intro x _
  rw [← jetField_eq hEI hk]
  exact (hasDerivAt_modeJet (decayRate EI k) (-1) c x (.inl rfl)).hasDerivWithinAt

/-- For `EI > 0` and `k > 0`, the profile `deflection EI k P` satisfies the point-load problem:
it solves the equations on both half-lines, decays, and produces the prescribed jump at zero. -/
theorem isPointLoadSolution_deflection {EI k : ℝ} (hEI : 0 < EI) (hk : 0 < k) (P : ℝ) :
    IsPointLoadSolution EI k P (deflection EI k P) := by
  let β := decayRate EI k
  let a := P * β / (2 * k)
  let u := modeJet β (-1) (a, a)
  have hjet : IsHalfLineJet EI k u := isHalfLineJet_modeJet_neg hEI hk (a, a)
  have hdec : Tendsto (fun x ↦ u x 0) atTop (𝓝 0) := mode_decay (decayRate_pos hEI hk) (a, a)
  refine ⟨u, u, hjet, hjet, ?_, hdec, hdec, ?_, rfl, ?_⟩
  · intro x hx
    rw [deflection_neg, deflection_eq_mode hx]
    exact ⟨rfl, rfl⟩
  · norm_num [u, modeJet_zero]
  · norm_num [u, modeJet_zero]
    linear_combination decayRate_shear_eq hEI hk P

/-! ## D. Uniqueness from the initial jets and decay -/

private lemma jet_eqOn_of_eq_zero {β : ℝ} {u v : ℝ → Fin 4 → ℝ}
    (hu : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt u (jetField β (u x)) (Ici 0) x)
    (hv : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt v (jetField β (v x)) (Ici 0) x)
    (h0 : u 0 = v 0) : EqOn u v (Ici 0) := by
  intro x hx
  have hL : ∀ _ : ℝ, LipschitzWith ‖jetMap β‖₊ (jetField β) := by
    intro _
    have hm : (⇑(jetMap β)) = jetField β := funext (jetMap_apply β)
    rw [← hm]
    exact (jetMap β).lipschitzWith
  have hc (f : ℝ → Fin 4 → ℝ)
      (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (jetField β (f t)) (Ici 0) t) :
      ContinuousOn f (Icc 0 x) := by
    intro t ht
    exact (hf t ht.1).continuousWithinAt.mono (fun _ hy ↦ hy.1)
  have hd (f : ℝ → Fin 4 → ℝ)
      (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (jetField β (f t)) (Ici 0) t) :
      ∀ t ∈ Ico 0 x, HasDerivWithinAt f (jetField β (f t)) (Ici t) t := by
    intro t ht
    exact (hf t ht.1).mono (Ici_subset_Ici.mpr ht.1)
  exact ODE_solution_unique hL (hc _ hu) (hd _ hu) (hc _ hv) (hd _ hv) h0 ⟨hx, le_rfl⟩

private lemma exists_mode_coeffs {β : ℝ} (hβ : 0 < β) (z : Fin 4 → ℝ) :
    ∃ c d : ℝ × ℝ, modeJet β (-1) c 0 + modeJet β 1 d 0 = z := by
  let p := z 1 / β
  let q := z 2 / (2 * β ^ 2)
  let r := z 3 / (2 * β ^ 3)
  refine ⟨((2 * z 0 + r - p) / 4, (p + r - 2 * q) / 4),
    ((2 * z 0 - r + p) / 4, (p + r + 2 * q) / 4), ?_⟩
  rw [modeJet_zero, modeJet_zero]
  funext i
  fin_cases i <;> norm_num [p, q, r] <;> field_simp [hβ.ne'] <;> ring

private lemma sinusoid_zero {β : ℝ} (hβ : 0 < β) (d : ℝ × ℝ)
    (h : Tendsto (fun x : ℝ ↦ d.1 * Real.cos (β * x) + d.2 * Real.sin (β * x))
      atTop (𝓝 0)) : d = 0 := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi)) atTop atTop :=
    Tendsto.atTop_mul_const (by positivity) tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi) / β) atTop atTop :=
    hn.atTop_div_const hβ
  have hq : Tendsto (fun n : ℕ ↦ (Real.pi / 2 + (n : ℝ) * (2 * Real.pi)) / β) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hβ.le) hp
  have cancel (a : ℝ) : β * (a / β) = a := by field_simp
  have hsin (n : ℕ) : Real.sin (n * (2 * Real.pi)) = 0 := by
    simpa only [zero_add, Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 n
  have h1 : Tendsto (fun _ : ℕ ↦ d.1) atTop (𝓝 0) := by
    simpa only [Function.comp_def, cancel, Real.cos_nat_mul_two_pi, hsin,
      mul_one, mul_zero, add_zero] using h.comp hp
  have h2 : Tendsto (fun _ : ℕ ↦ d.2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, cancel, Real.cos_add_nat_mul_two_pi,
      Real.sin_add_nat_mul_two_pi, Real.cos_pi_div_two, Real.sin_pi_div_two,
      mul_one, mul_zero, zero_add] using h.comp hq
  exact Prod.ext (tendsto_nhds_unique tendsto_const_nhds h1)
    (tendsto_nhds_unique tendsto_const_nhds h2)

private lemma eqOn_decaying_mode {β : ℝ} (hβ : 0 < β) (u : ℝ → Fin 4 → ℝ)
    (hu : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt u (jetField β (u x)) (Ici 0) x)
    (hdec : Tendsto (fun x ↦ u x 0) atTop (𝓝 0)) :
    ∃ c : ℝ × ℝ, EqOn u (modeJet β (-1) c) (Ici 0) := by
  obtain ⟨c, d, h0⟩ := exists_mode_coeffs hβ (u 0)
  let v := fun x ↦ modeJet β (-1) c x + modeJet β 1 d x
  have hv (x : ℝ) (_ : x ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt v (jetField β (v x)) (Ici 0) x := by
    have hv' := (hasDerivAt_modeJet β (-1) c x (.inl rfl)).add
      (hasDerivAt_modeJet β 1 d x (.inr rfl))
    rw [← jetMap_apply, ← jetMap_apply, ← map_add] at hv'
    rw [← jetMap_apply]
    exact hv'.hasDerivWithinAt
  have heq := jet_eqOn_of_eq_zero hu hv h0.symm
  have hd : Tendsto (mode β 1 d) atTop (𝓝 0) := by
    have hsub : Tendsto (fun x ↦ u x 0 - mode β (-1) c x) atTop (𝓝 0) := by
      simpa only [sub_zero] using hdec.sub (mode_decay hβ c)
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [heq hx]
    change mode β (-1) c x + mode β 1 d x - mode β (-1) c x = mode β 1 d x
    ring
  have htrig : Tendsto (fun x : ℝ ↦ d.1 * Real.cos (β * x) + d.2 * Real.sin (β * x))
      atTop (𝓝 0) := by
    have ht : Tendsto (fun x ↦ Real.exp (-β * x) * mode β 1 d x) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_exp_neg_mul hβ).mul hd
    refine ht.congr' (Eventually.of_forall (fun x ↦ ?_))
    simp only [mode, one_mul, ← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel,
      Real.exp_zero]
  have hd0 := sinusoid_zero hβ d htrig
  refine ⟨c, fun x hx ↦ ?_⟩
  rw [heq hx]
  change modeJet β (-1) c x + modeJet β 1 d x = modeJet β (-1) c x
  have z : modeJet β 1 (0 : ℝ × ℝ) x = 0 := by
    have hz : ∀ n : ℕ, (nextCoeff β 1)^[n] (0 : ℝ × ℝ) = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [nextCoeff]
    funext i
    simp [modeJet, hz, mode]
  rw [hd0, z, add_zero]

/-- For `EI > 0` and `k > 0`, any decaying solution `w` with signed load `P` and the prescribed
interface conditions equals `deflection EI k P`. -/
theorem IsPointLoadSolution.eq_deflection {EI k P : ℝ} {w : ℝ → ℝ}
    (h : IsPointLoadSolution EI k P w) (hEI : 0 < EI) (hk : 0 < k) :
    w = deflection EI k P := by
  obtain ⟨u, v, hu, hv, hw, huD, hvD, h1, h2, h3⟩ := h
  let β := decayRate EI k
  have hb : 0 < β := decayRate_pos hEI hk
  have field (f : ℝ → Fin 4 → ℝ) (hf : IsHalfLineJet EI k f) :
      ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt f (jetField β (f x)) (Ici 0) x := by
    intro x hx
    rw [jetField_eq hEI hk]
    exact hf x hx
  obtain ⟨c, hc⟩ := eqOn_decaying_mode hb u (field u hu) huD
  obtain ⟨d, hd⟩ := eqOn_decaying_mode hb v (field v hv) hvD
  have hu0 := hc (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  have hv0 := hd (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  have h0 : u 0 0 = v 0 0 :=
    (hw 0 le_rfl).1.trans (by simpa only [neg_zero] using (hw 0 le_rfl).2.symm)
  rw [hu0, hv0, modeJet_zero, modeJet_zero] at h0 h1 h2 h3
  norm_num [hb.ne'] at h0 h1 h2 h3
  have dc : d = c := Prod.ext h0.symm h2.symm
  have hc1 : c.1 = c.2 := by
    rw [← h0, ← h2] at h1
    have hz : (2 * β) * (c.2 - c.1) = 0 := by linear_combination h1
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by positivity))).symm
  have ca : c.1 = P * β / (2 * k) := by
    rw [← h0, ← h2, ← hc1] at h3
    have hh : (8 * EI * β ^ 3) * c.1 = P := by linear_combination h3
    exact mul_left_cancel₀ (by positivity) (hh.trans (decayRate_shear_eq hEI hk P).symm)
  have cc : c = (P * β / (2 * k), P * β / (2 * k)) := Prod.ext ca (hc1.symm.trans ca)
  funext x
  by_cases hx : 0 ≤ x
  · rw [deflection_eq_mode hx, ← (hw x hx).1, hc hx, cc]
    rfl
  · have hn : 0 ≤ -x := neg_nonneg.mpr (le_of_not_ge hx)
    have hw' : w x = v (-x) 0 := by simpa only [neg_neg] using (hw (-x) hn).2.symm
    calc
      w x = v (-x) 0 := hw'
      _ = deflection EI k P (-x) := by rw [hd hn, dc, cc, deflection_eq_mode hn]; rfl
      _ = deflection EI k P x := deflection_neg EI k P x

/-- For `EI > 0` and `k > 0`, there is exactly one decaying solution for signed load `P`. -/
theorem existsUnique_pointLoadSolution {EI k : ℝ} (hEI : 0 < EI) (hk : 0 < k) (P : ℝ) :
    ∃! w, IsPointLoadSolution EI k P w :=
  ⟨deflection EI k P, isPointLoadSolution_deflection hEI hk P,
    fun _ h ↦ h.eq_deflection hEI hk⟩

/-- For positive bending stiffness `EI` and foundation modulus `k`, a displacement `w` satisfies
the decaying point-load problem with signed load `P` exactly when it equals
`deflection EI k P`, the explicit decaying profile. -/
theorem isPointLoadSolution_iff {EI k P : ℝ} {w : ℝ → ℝ} (hEI : 0 < EI) (hk : 0 < k) :
    IsPointLoadSolution EI k P w ↔ w = deflection EI k P :=
  ⟨fun h ↦ h.eq_deflection hEI hk, fun h ↦ h ▸ isPointLoadSolution_deflection hEI hk P⟩

/-! ## E. Scalar derivatives and the signed shear jump -/

private lemma eqOn_iteratedDerivWithin_jet {EI k : ℝ} {u : ℝ → Fin 4 → ℝ} {w : ℝ → ℝ}
    (hu : IsHalfLineJet EI k u) (hw : EqOn w (fun x ↦ u x 0) (Ici 0)) (j : Fin 4) :
    EqOn (iteratedDerivWithin j.val w (Ici 0)) (fun x ↦ u x j) (Ici 0) := by
  have hstep (n : Fin 3)
      (hn : EqOn (iteratedDerivWithin n.val w (Ici 0)) (fun x ↦ u x n.castSucc) (Ici 0)) :
      EqOn (iteratedDerivWithin (n.val + 1) w (Ici 0)) (fun x ↦ u x n.succ) (Ici 0) := by
    intro x hx
    have h : HasDerivWithinAt (fun t ↦ u t n.castSucc) (u x n.succ) (Ici 0) x := by
      fin_cases n <;> exact hasDerivWithinAt_pi.mp (hu x hx) _
    rw [iteratedDerivWithin_succ]
    exact (h.congr_of_mem hn hx).derivWithin (uniqueDiffOn_Ici 0 x hx)
  have hzero : EqOn (iteratedDerivWithin 0 w (Ici 0)) (fun x ↦ u x 0) (Ici 0) := by
    rwa [iteratedDerivWithin_zero]
  fin_cases j
  · exact hzero
  · exact hstep 0 hzero
  · exact hstep 1 (hstep 0 hzero)
  · exact hstep 2 (hstep 1 (hstep 0 hzero))

/-- If `EI ≠ 0` and `w` agrees with the zeroth component of a half-line jet on `[0, ∞)`, then at
any `x ≥ 0` the scalar equation is `EI * w''''(x) + k * w(x) = 0`. The fourth derivative is
taken within `[0, ∞)`, in the jet's outward coordinate. -/
lemma IsHalfLineJet.beamEquation {EI k : ℝ} {u : ℝ → Fin 4 → ℝ} {w : ℝ → ℝ}
    (hu : IsHalfLineJet EI k u) (hw : EqOn w (fun x ↦ u x 0) (Ici 0))
    (hEI : EI ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    EI * iteratedDerivWithin 4 w (Ici 0) x + k * w x = 0 := by
  have h : HasDerivWithinAt (fun t ↦ u t 3) (-(k / EI) * u x 0) (Ici 0) x :=
    hasDerivWithinAt_pi.mp (hu x hx) 3
  have he : derivWithin (iteratedDerivWithin 3 w (Ici 0)) (Ici 0) x = -(k / EI) * u x 0 :=
    (h.congr_of_mem (eqOn_iteratedDerivWithin_jet hu hw 3) hx).derivWithin
      (uniqueDiffOn_Ici 0 x hx)
  rw [show 4 = 3 + 1 from rfl, iteratedDerivWithin_succ, he, hw hx]
  field_simp [hEI]
  ring

/-- For `EI > 0` and `k > 0`, the absolute deflection at every `x : ℝ` is at most
`2 * |P * β / (2 * k)|`, where `β = decayRate EI k`. -/
lemma abs_deflection_le {EI k : ℝ} (hEI : 0 < EI) (hk : 0 < k) (P x : ℝ) :
    |deflection EI k P x| ≤ 2 * |P * decayRate EI k / (2 * k)| := by
  let β := decayRate EI k
  have he : Real.exp (-β * |x|) ≤ 1 := by
    rw [← Real.exp_zero, Real.exp_le_exp]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (decayRate_pos hEI hk).le) (abs_nonneg x)
  have ht : |Real.cos (β * |x|) + Real.sin (β * |x|)| ≤ 2 := by
    calc
      _ ≤ |Real.cos (β * |x|)| + |Real.sin (β * |x|)| := abs_add_le _ _
      _ ≤ 2 := by linarith [Real.abs_cos_le_one (β * |x|), Real.abs_sin_le_one (β * |x|)]
  unfold deflection
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ |P * β / (2 * k)| * (1 * 2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul he ht (abs_nonneg _) (by norm_num)) (abs_nonneg _)
    _ = _ := by ring

/-- By symmetry the slope at the load is zero. This is a two-sided derivative. -/
lemma hasDerivAt_deflection_zero (EI k P : ℝ) :
    HasDerivAt (deflection EI k P) 0 0 := by
  let β := decayRate EI k
  let a := P * β / (2 * k)
  have hmode : HasDerivAt (mode β (-1) (a, a)) 0 0 := by
    convert hasDerivAt_mode β (-1) (a, a) 0 using 1
    simp [mode, nextCoeff]
  have hr : HasDerivWithinAt (deflection EI k P) 0 (Ici 0) 0 :=
    hmode.hasDerivWithinAt.congr_of_mem (fun _ hx ↦ deflection_eq_mode hx) le_rfl
  have hl : HasDerivWithinAt (fun x ↦ mode β (-1) (a, a) (-x)) 0 (Iic 0) 0 := by
    have hmode' : HasDerivAt (mode β (-1) (a, a)) 0 (-(0 : ℝ)) := by
      simpa only [neg_zero] using hmode
    simpa only [Function.comp_def, zero_mul] using
      (hmode'.comp 0 (hasDerivAt_id (0 : ℝ)).neg).hasDerivWithinAt (s := Iic 0)
  have hl' : HasDerivWithinAt (deflection EI k P) 0 (Iic 0) 0 :=
    hl.congr_of_mem (fun x hx ↦ (deflection_neg EI k P x).symm.trans
      (deflection_eq_mode (neg_nonneg.mpr hx))) le_rfl
  have hU : Ici (0 : ℝ) ∪ Iic 0 = univ := by
    ext x
    exact iff_true_intro (le_total 0 x)
  exact (hr.union hl').hasDerivAt (hU ▸ univ_mem)

/-- For `EI > 0` and `k > 0`, the one-sided third derivative of `deflection EI k P` at zero
on `[0, ∞)`, multiplied by `EI`, is `P / 2`. -/
lemma ei_mul_iteratedDerivWithin_three_deflection_zero {EI k : ℝ} (hEI : 0 < EI) (hk : 0 < k)
    (P : ℝ) : EI * iteratedDerivWithin 3 (deflection EI k P) (Ici 0) 0 = P / 2 := by
  let β := decayRate EI k
  let a := P * β / (2 * k)
  let u := modeJet β (-1) (a, a)
  have hu : IsHalfLineJet EI k u := isHalfLineJet_modeJet_neg hEI hk (a, a)
  have hw : EqOn (deflection EI k P) (fun x ↦ u x 0) (Ici 0) :=
    fun _ hx ↦ deflection_eq_mode hx
  have h3 : iteratedDerivWithin 3 (deflection EI k P) (Ici 0) 0 = u 0 3 :=
    eqOn_iteratedDerivWithin_jet hu hw 3 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  rw [h3]
  change EI * modeJet β (-1) (a, a) 0 3 = P / 2
  rw [modeJet_zero]
  norm_num
  linear_combination decayRate_shear_eq hEI hk P / 2

/-- For `EI > 0` and `k > 0`, the jump `EI * (w'''(0+) - w'''(0-))` of the profile `w` is `P`.
The one-sided derivatives use the physical coordinate, so the left derivative has the opposite
sign from the right. -/
lemma ei_mul_thirdDerivative_jump {EI k : ℝ} (hEI : 0 < EI) (hk : 0 < k) (P : ℝ) :
    EI * (iteratedDerivWithin 3 (deflection EI k P) (Ici 0) 0 -
      iteratedDerivWithin 3 (deflection EI k P) (Iic 0) 0) = P := by
  open scoped Pointwise in
  have hn : -(Ici (0 : ℝ)) = Iic 0 := by
    ext x
    simp
  have h : (fun x ↦ deflection EI k P (-x)) = deflection EI k P :=
    funext (deflection_neg EI k P)
  have he := iteratedDerivWithin_comp_neg (n := 3) (f := deflection EI k P) (s := Ici 0) 0
  rw [h, hn] at he
  norm_num at he
  have hr := ei_mul_iteratedDerivWithin_three_deflection_zero hEI hk P
  linear_combination 2 * hr - EI * he

end Mechanics.WinklerBeam
