/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Mechanics.PoinsotEnergy
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heteroclinic orbits of the torque-free Euler equations

## i. Overview

On the critical level, the ratio of the squares of the first and third components
is fixed. Neither component vanishes away from the two intermediate-axis equilibria.
Their signs therefore distinguish the open arcs. On each arc the second component
runs through the full interval `(-r, r)` and determines the point uniquely.

## ii. Key results

`separatrix_orbit` constructs a global solution through each nonstationary point of
the critical level. The image is the entire connected component after deleting the
equilibria, and the limits at the two ends of time are opposite equilibria.

## iii. References

Derived here from the definitions of `momentumField` and `momentumPolhode` using
the hyperbolic secant and tangent written as rational functions of the exponential.
-/

@[expose] public section

open Filter Topology Set
open scoped Matrix

namespace Mechanics.Poinsot

private noncomputable def lateral (u : ℝ) := 2 * u / (1 + u ^ 2)
private noncomputable def axial (u : ℝ) := (u ^ 2 - 1) / (1 + u ^ 2)

private lemma unitProfile (u : ℝ) : lateral u ^ 2 + axial u ^ 2 = 1 := by
  unfold lateral axial
  field_simp
  ring

private lemma profileDerivs (t : ℝ) :
    HasDerivAt (fun u => lateral (Real.exp u))
      (-lateral (Real.exp t) * axial (Real.exp t)) t ∧
    HasDerivAt (fun u => axial (Real.exp u)) (lateral (Real.exp t) ^ 2) t := by
  have h := Real.hasDerivAt_exp t
  have d := (h.pow 2).const_add 1
  have hn : 1 + Real.exp t ^ 2 ≠ 0 := by positivity
  constructor
  · apply ((h.const_mul 2).div d hn).congr_deriv
    norm_num [lateral, axial]
    field_simp
    ring
  · apply (((h.pow 2).sub_const 1).div d hn).congr_deriv
    norm_num [lateral]
    field_simp
    ring

private noncomputable def arc (p q r t : ℝ) : Fin 3 → ℝ :=
  ![p * lateral (Real.exp t), r * axial (Real.exp t), q * lateral (Real.exp t)]

private lemma ends (p q r : ℝ) :
    Tendsto (arc p q r) atBot (𝓝 ![0, -r, 0]) ∧
    Tendsto (arc p q r) atTop (𝓝 ![0, r, 0]) := by
  have hc : Continuous lateral := by unfold lateral; fun_prop (disch := intro x; positivity)
  have hd : Continuous axial := by unfold axial; fun_prop (disch := intro x; positivity)
  have left : Tendsto (fun t => lateral (Real.exp t)) atBot (𝓝 0) := by
    simpa [Function.comp_def, lateral] using (hc.tendsto 0).comp Real.tendsto_exp_atBot
  have down : Tendsto (fun t => axial (Real.exp t)) atBot (𝓝 (-1)) := by
    simpa [Function.comp_def, axial] using (hd.tendsto 0).comp Real.tendsto_exp_atBot
  have right : Tendsto (fun t => lateral (Real.exp t)) atTop (𝓝 0) := by
    apply (left.comp tendsto_neg_atTop_atBot).congr'
    filter_upwards with t
    simp only [Function.comp_apply, Real.exp_neg, lateral]
    field_simp
    ring
  have up : Tendsto (fun t => axial (Real.exp t)) atTop (𝓝 1) := by
    have h := (down.comp tendsto_neg_atTop_atBot).neg
    rw [neg_neg] at h
    apply h.congr'
    filter_upwards with t
    simp only [Function.comp_apply, Real.exp_neg, axial]
    field_simp
    ring
  constructor
  · apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · simpa [arc] using left.const_mul p
    · simpa [arc] using down.const_mul r
    · simpa [arc] using left.const_mul q
  · apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · simpa [arc] using right.const_mul p
    · simpa [arc] using up.const_mul r
    · simpa [arc] using right.const_mul q

variable {a b c r p q k : ℝ} {L : Fin 3 → ℝ}

-- The first and third components have a fixed signed ratio on any one arc.
private lemma dynamics (pRate : p * k = (1 / b - 1 / c) * q * r)
    (qRate : q * k = (1 / a - 1 / b) * p * r)
    (rRate : r * k = (1 / a - 1 / c) * p * q) (u : ℝ) :
    IsIntegralCurve (fun t => arc p q r (k * t + u))
      (fun _ => momentumField ![a, b, c]) := by
  intro t
  have ht : HasDerivAt (fun v => k * v + u) k t := by
    simpa using ((hasDerivAt_id' t).const_mul k).add_const u
  obtain ⟨dx, dy⟩ := profileDerivs (k * t + u)
  have hx := dx.comp t ht
  have hy := dy.comp t ht
  let x := lateral (Real.exp (k * t + u))
  let y := axial (Real.exp (k * t + u))
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · apply (hx.const_mul p).congr_deriv
    change p * (-x * y * k) = r * y * (q * x / c) - q * x * (r * y / b)
    simp only [div_eq_mul_inv] at pRate ⊢
    linarith only [congrArg (fun v => v * x * y) pRate]
  · apply (hy.const_mul r).congr_deriv
    change r * (x ^ 2 * k) = q * x * (p * x / a) - p * x * (q * x / c)
    simp only [div_eq_mul_inv] at rRate ⊢
    linarith only [congrArg (fun v => v * x ^ 2) rRate]
  · apply (hx.const_mul q).congr_deriv
    change q * (-x * y * k) = p * x * (r * y / b) - r * y * (p * x / a)
    simp only [div_eq_mul_inv] at qRate ⊢
    linarith only [congrArg (fun v => v * x * y) qRate]

private lemma window (hr : 0 < r) {y : ℝ} (hy : y ^ 2 < r ^ 2) (p q : ℝ) :
    ∃ u, arc p q r u 1 = y := by
  have lim := ends p q r
  have lo : Tendsto (fun t => arc p q r t 1) atBot (𝓝 (-r)) := tendsto_pi_nhds.mp lim.1 1
  have hi : Tendsto (fun t => arc p q r t 1) atTop (𝓝 r) := tendsto_pi_nhds.mp lim.2 1
  have h : |y| < r := by simpa only [abs_of_pos hr] using sq_lt_sq.mp hy
  obtain ⟨u, hu⟩ := (lo.eventually_lt_const (abs_lt.mp h).1).exists
  obtain ⟨v, hv⟩ := (hi.eventually_const_lt (abs_lt.mp h).2).exists
  have hc : Continuous (fun t => arc p q r t 1) := by
    change Continuous (fun t => r * axial (Real.exp t))
    unfold axial
    fun_prop (disch := intro x; positivity)
  obtain ⟨w, _, hw⟩ := isPreconnected_univ.intermediate_value (mem_univ u) (mem_univ v)
    hc.continuousOn (show y ∈ Icc _ _ from ⟨hu.le, hv.le⟩)
  exact ⟨w, hw⟩

private noncomputable def openLevel (a b c r : ℝ) : Set (Fin 3 → ℝ) :=
  momentumPolhode ![a, b, c] r (r ^ 2 / (2 * b)) \ {![0, r, 0], ![0, -r, 0]}

private lemma levelEq (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    L ∈ openLevel a b c r ↔
      L 0 ^ 2 + L 1 ^ 2 + L 2 ^ 2 = r ^ 2 ∧
      (1 / a - 1 / b) * L 0 ^ 2 = (1 / b - 1 / c) * L 2 ^ 2 ∧ L 1 ^ 2 < r ^ 2 := by
  have h := (poinsotPolhode_coordinates ha hab.le hbc.le r (r ^ 2 / (2 * b))).2 L
  have sphere : L ⬝ᵥ L = L 0 ^ 2 + L 1 ^ 2 + L 2 ^ 2 := by
    rw [Matrix.vec3_dotProduct]
    ring
  rw [sphere] at h
  unfold openLevel
  rw [Set.mem_sdiff, h, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hs, he⟩, ne⟩
    refine ⟨hs, ?_, ?_⟩
    · rw [← hs] at he
      simp only [div_eq_mul_inv, mul_inv_rev] at he ⊢
      linarith only [he]
    · by_contra! hy
      have x : L 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (L 2)])
      have z : L 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (L 0)])
      rw [x, z] at hs
      have yy : L 1 ^ 2 = r ^ 2 := by linarith
      apply ne
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp yy with e | e
      · left; funext i; fin_cases i <;> simp [x, z, e]
      · right; funext i; fin_cases i <;> simp [x, z, e]
  · rintro ⟨hs, he, hy⟩
    refine ⟨⟨hs, ?_⟩, ?_⟩
    · rw [← hs]
      simp only [div_eq_mul_inv, mul_inv_rev] at he ⊢
      linarith only [he]
    · rintro (rfl | rfl) <;> simp at hy

private lemma offAxis (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hL : L ∈ openLevel a b c r) : L 0 ≠ 0 ∧ L 2 ≠ 0 := by
  obtain ⟨hs, he, hy⟩ := (levelEq ha hab hbc).mp hL
  have hA := sub_pos.mpr (one_div_lt_one_div_of_lt ha hab)
  have hB := sub_pos.mpr (one_div_lt_one_div_of_lt (ha.trans hab) hbc)
  constructor
  · intro h
    rw [h] at hs he
    have e := mul_pos hB (show 0 < L 2 ^ 2 by linarith only [hs, hy])
    linarith only [e, he]
  · intro h
    rw [h] at hs he
    have e := mul_pos hA (show 0 < L 0 ^ 2 by linarith only [hs, hy])
    linarith only [e, he]

private lemma signedEq {x y d : ℝ} (hx : 0 < d * x) (hy : 0 < d * y)
    (eq : x ^ 2 = y ^ 2) : x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e | e
  · exact e
  · rw [e, mul_neg] at hx
    linarith

-- Equality of the axial coordinate fixes both transverse squares. On a chosen
-- component the signs remove the remaining ambiguity.
private lemma samePoint (ha : 0 < a) (hab : a < b) (hbc : b < c) {M : Fin 3 → ℝ}
    (hL : L ∈ openLevel a b c r) (hM : M ∈ openLevel a b c r) (e : M 1 = L 1)
    (x : 0 < p * L 0) (z : 0 < q * L 2) (x' : 0 < p * M 0) (z' : 0 < q * M 2) : M = L := by
  obtain ⟨s, h, _⟩ := (levelEq ha hab hbc).mp hL
  obtain ⟨s', h', _⟩ := (levelEq ha hab hbc).mp hM
  rw [e] at s'
  have d : 0 < 1 / a - 1 / c := sub_pos.mpr (one_div_lt_one_div_of_lt ha (hab.trans hbc))
  have ex : M 0 ^ 2 = L 0 ^ 2 := by
    apply mul_left_cancel₀ d.ne'
    have t := congrArg (fun w => (1 / b - 1 / c) * w) (s'.trans s.symm)
    linarith only [h, h', t]
  have ez : M 2 ^ 2 = L 2 ^ 2 := by linarith only [s, s', ex]
  funext i
  fin_cases i
  · exact signedEq x' x ex
  · exact e
  · exact signedEq z' z ez

private lemma keepsSign {S : Set (Fin 3 → ℝ)} {M : Fin 3 → ℝ} {i : Fin 3}
    (ne : ∀ X ∈ S, X i ≠ 0) (hL : L ∈ S) (hM : M ∈ connectedComponentIn S L)
    (h : 0 < p * L i) : 0 < p * M i := by
  by_contra! neg
  have hc : Continuous (fun X : Fin 3 → ℝ => p * X i) := continuous_const.mul (continuous_apply i)
  obtain ⟨X, hX, eq⟩ := isPreconnected_connectedComponentIn.intermediate_value hM
    (mem_connectedComponentIn hL) hc.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨neg, h.le⟩)
  exact (mul_ne_zero (left_ne_zero_of_mul h.ne') (ne X (connectedComponentIn_subset _ _ hX))) eq

private lemma directions (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr : 0 < r) (hL : L ∈ openLevel a b c r) :
    ∃ p q : ℝ, 0 < p * L 0 ∧ 0 < q * L 2 ∧ p ^ 2 + q ^ 2 = r ^ 2 ∧
      (1 / a - 1 / b) * p ^ 2 = (1 / b - 1 / c) * q ^ 2 := by
  obtain ⟨s, h, small⟩ := (levelEq ha hab hbc).mp hL
  obtain ⟨nx, nz⟩ := offAxis ha hab hbc hL
  let w := Real.sqrt (r ^ 2 - L 1 ^ 2)
  have hw : 0 < w := Real.sqrt_pos.mpr (sub_pos.mpr small)
  have sqw : w ^ 2 = L 0 ^ 2 + L 2 ^ 2 := by
    unfold w
    rw [Real.sq_sqrt (sub_nonneg.mpr small.le)]
    linarith only [s]
  let d := r / w
  have hd : 0 < d := div_pos hr hw
  refine ⟨d * L 0, d * L 2, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc]
    exact mul_pos hd (mul_self_pos.mpr nx)
  · rw [mul_assoc]
    exact mul_pos hd (mul_self_pos.mpr nz)
  · rw [mul_pow, mul_pow, ← mul_add, ← sqw, ← mul_pow]
    exact congrArg (fun v : ℝ => v ^ 2) (div_mul_cancel₀ r hw.ne')
  · rw [mul_pow, mul_pow]
    linarith only [congrArg (fun v => d ^ 2 * v) h]

private lemma inArc (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hp : p ≠ 0) (hq : q ≠ 0) (norm : p ^ 2 + q ^ 2 = r ^ 2)
    (bal : (1 / a - 1 / b) * p ^ 2 = (1 / b - 1 / c) * q ^ 2) (t : ℝ) :
    arc p q r t ∈ openLevel a b c r ∧
    0 < p * arc p q r t 0 ∧ 0 < q * arc p q r t 2 := by
  let x := lateral (Real.exp t)
  let y := axial (Real.exp t)
  have hx : 0 < x := by unfold x lateral; positivity
  have unit : x ^ 2 + y ^ 2 = 1 := unitProfile _
  have sphere : (p * x) ^ 2 + (r * y) ^ 2 + (q * x) ^ 2 = r ^ 2 := by
    linarith only [congrArg (fun w => r ^ 2 * w) unit, congrArg (fun w => w * x ^ 2) norm]
  rw [levelEq ha hab hbc]
  refine ⟨⟨sphere, ?_, ?_⟩, ?_, ?_⟩
  · change (1 / a - 1 / b) * (p * x) ^ 2 = (1 / b - 1 / c) * (q * x) ^ 2
    linarith only [congrArg (fun w => w * x ^ 2) bal]
  · change (r * y) ^ 2 < r ^ 2
    linarith only [sphere, sq_pos_of_ne_zero (mul_ne_zero hp hx.ne'), sq_nonneg (q * x)]
  · exact (mul_assoc p p x) ▸ mul_pos (mul_self_pos.mpr hp) hx
  · exact (mul_assoc q q x) ▸ mul_pos (mul_self_pos.mpr hq) hx

private lemma rates (hr : 0 < r) (norm : p ^ 2 + q ^ 2 = r ^ 2)
    (bal : (1 / a - 1 / b) * p ^ 2 = (1 / b - 1 / c) * q ^ 2)
    (rate : r * k = (1 / a - 1 / c) * p * q) :
    p * k = (1 / b - 1 / c) * q * r ∧ q * k = (1 / a - 1 / b) * p * r := by
  constructor
  · apply mul_left_cancel₀ hr.ne'
    linarith only [congrArg (fun w => p * w) rate, congrArg (fun w => q * w) bal,
      congrArg (fun w => (1 / b - 1 / c) * q * w) norm]
  · apply mul_left_cancel₀ hr.ne'
    linarith only [congrArg (fun w => q * w) rate, congrArg (fun w => p * w) bal,
      congrArg (fun w => (1 / a - 1 / b) * p * w) norm]

private lemma component (ha : 0 < a) (hab : a < b) (hbc : b < c) (hr : 0 < r)
    (hL : L ∈ openLevel a b c r) (x : 0 < p * L 0) (z : 0 < q * L 2)
    (norm : p ^ 2 + q ^ 2 = r ^ 2)
    (bal : (1 / a - 1 / b) * p ^ 2 = (1 / b - 1 / c) * q ^ 2) :
    range (arc p q r) = connectedComponentIn (openLevel a b c r) L := by
  have mem := inArc ha hab hbc (left_ne_zero_of_mul x.ne') (left_ne_zero_of_mul z.ne') norm bal
  have covers (M : Fin 3 → ℝ) (hM : M ∈ connectedComponentIn (openLevel a b c r) L) :
      M ∈ range (arc p q r) := by
    have h := connectedComponentIn_subset _ _ hM
    obtain ⟨u, hu⟩ := window hr ((levelEq ha hab hbc).mp h).2.2 p q
    have m0 := keepsSign (fun _ e => (offAxis ha hab hbc e).1) hL hM x
    have m2 := keepsSign (fun _ e => (offAxis ha hab hbc e).2) hL hM z
    exact ⟨u, samePoint ha hab hbc h (mem u).1 hu m0 m2 (mem u).2.1 (mem u).2.2⟩
  have cont : Continuous (arc p q r) := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun t => p * lateral (Real.exp t))
      unfold lateral
      fun_prop (disch := intro t; positivity)
    · change Continuous (fun t => r * axial (Real.exp t))
      unfold axial
      fun_prop (disch := intro t; positivity)
    · change Continuous (fun t => q * lateral (Real.exp t))
      unfold lateral
      fun_prop (disch := intro t; positivity)
  refine Set.Subset.antisymm ?_ (fun M h => covers M h)
  apply (isPreconnected_range cont).subset_connectedComponentIn
    (covers L (mem_connectedComponentIn hL))
  rintro _ ⟨t, rfl⟩
  exact (mem t).1

/-- For `0 < a < b < c` and `r > 0`, every point of the momentum polhode of energy
`r²/(2b)` other than the two intermediate-axis equilibria lies on a global Euler orbit
through it at time zero. Its image is exactly its connected component after deleting
those equilibria, and its limits as time tends to negative and positive infinity are
`(0, r, 0)` and `(0, -r, 0)` in one order or the other. -/
theorem separatrix_orbit (ha : 0 < a) (hab : a < b) (hbc : b < c) (hr : 0 < r) :
    let J := ![a, b, c]
    let P := momentumPolhode J r (r ^ 2 / (2 * b))
    ∀ L ∈ P \ {![0, r, 0], ![0, -r, 0]},
      ∃ γ : ℝ → Fin 3 → ℝ, γ 0 = L ∧
        IsIntegralCurve γ (fun _ => momentumField J) ∧
        range γ = connectedComponentIn (P \ {![0, r, 0], ![0, -r, 0]}) L ∧
        ((Tendsto γ atBot (𝓝 ![0, r, 0]) ∧ Tendsto γ atTop (𝓝 ![0, -r, 0])) ∨
         (Tendsto γ atBot (𝓝 ![0, -r, 0]) ∧ Tendsto γ atTop (𝓝 ![0, r, 0]))) := by
  intro J P L hL
  change L ∈ openLevel a b c r at hL
  obtain ⟨p, q, x, z, norm, bal⟩ := directions ha hab hbc hr hL
  have image := component ha hab hbc hr hL x z norm bal
  have mem : L ∈ range (arc p q r) := by rw [image]; exact mem_connectedComponentIn hL
  obtain ⟨u, hu⟩ := mem
  let k := (1 / a - 1 / c) * p * q / r
  have hk : k ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero
    (sub_pos.mpr (one_div_lt_one_div_of_lt ha (hab.trans hbc))).ne'
    (left_ne_zero_of_mul x.ne')) (left_ne_zero_of_mul z.ne')) hr.ne'
  have rate : r * k = (1 / a - 1 / c) * p * q := mul_div_cancel₀ _ hr.ne'
  obtain ⟨pk, qk⟩ := rates hr norm bal rate
  have onto : Function.Surjective (fun t => k * t + u) := by
    intro y
    refine ⟨(y - u) / k, ?_⟩
    change k * ((y - u) / k) + u = y
    rw [mul_div_cancel₀ _ hk, sub_add_cancel]
  refine ⟨arc p q r ∘ (fun t => k * t + u), by simpa using hu, dynamics pk qk rate u,
    (onto.range_comp _).trans image, ?_⟩
  obtain ⟨low, high⟩ := ends p q r
  rcases lt_or_gt_of_ne hk with neg | pos
  · exact Or.inl ⟨high.comp (tendsto_atTop_add_const_right _ u
      (Tendsto.const_mul_atBot_of_neg neg tendsto_id)), low.comp
      (tendsto_atBot_add_const_right _ u (Tendsto.const_mul_atTop_of_neg neg tendsto_id))⟩
  · exact Or.inr ⟨low.comp (tendsto_atBot_add_const_right _ u
      (Tendsto.const_mul_atBot pos tendsto_id)), high.comp
      (tendsto_atTop_add_const_right _ u (Tendsto.const_mul_atTop pos tendsto_id))⟩

end Mechanics.Poinsot
