/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ShiftCutSelection
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # Tests for the cuts of Lemma 8 (`RevenueCurveLaw.exists_cuts`)

The curves are `kink b s k q = min (b + s q) (k (1 - q))`, with knot `a` where `a (s + k) = k - b`:
affine with slope `s` on `[0, a]` and linear to `(1, 0)` on `[a, 1]`.

* **A computed cut, heterogeneous buyers.** Take `r₀ = 1/10` and buyers `min (3q) (1 - q)`
  (`a = 1/4`, peak `3/4`, knot price `3`) and `min (2q) (1 - q)` (`a = 1/3`, peak `2/3`, knot
  price `2`). Every outcome of `exists_cuts` has `θ = 2 > 1` and cuts `z = (1/4, 3/40)`:
  `1/10 + 3/4 + 3/20 = 1`. The second cut is strictly between the second buyer's selling
  quantiles `sellQuantile r 3 = 0` and `sellQuantile r 2 = 1/3`. The same witness is also checked
  directly.
* **Both alternatives at once.** With `r₀ = 1` and one buyer `min (2q) (1 - q)`, `r₀ + r(0) = 1`,
  and `θ = 2`, `z = 0` satisfy the second alternative.
* **The first alternative without the second.** With `r₀ = 1/2` and one buyer
  `min (1/2 + √q) ((4/3)(1 - q))` (`a = 1/4`), all hypotheses hold and `r₀ + r(0) = 1`, but no
  `θ > 1` and cut satisfy the second alternative. The only cut with `r₀ + r(z) = 1` is `z = 0`, and
  the chord bound from `0` fails near `0` for every `θ`.
* **The threshold is not unique.** With `r₀ = 1/3` and one buyer `min (2q) (1 - q)`, the upper
  normalization is an equality, the cut is `z = a = 1/3`, and both `θ = 3/2` and `θ = 2` satisfy
  the second alternative, but `θ = 5/2` does not.
* **The cuts are not unique.** With `r₀ = 1/3` and two buyers `min (2q) (1 - q)`, both
  `z = (1/6, 1/6)` and `z = (1/3, 0)` satisfy the second alternative with `θ = 2`.
* **`r₀` is any real.** With `r₀ = -1/2` and two buyers `min (3q) (1 - q)`, the theorem applies,
  and every cut is the knot `1/4`.
* **The empty family.** With no buyers the hypotheses force `r₀ = 1`.
* **The knot need not be the smallest maximizer.** `min (min (4q) (3/4)) ((3/2)(1 - q))` with
  `a = 1/2` meets the curve hypotheses and attains its peak `3/4` already at `3/16`, where the
  price is `4`; at the knot the price is `3/2`.
* **Each normalization is needed.**
  - Without `1 ≤ r₀ + ∑ rᵢ(aᵢ)`: `r₀ = 0` and one buyer `min (2q) (1 - q)` meet every other
    hypothesis, and the conclusion is false.
  - Without `r₀ + ∑ rᵢ(0) ≤ 1`: `r₀ = 1/2` and one buyer `min (3/4 + q) (1 - q)`
    (`a = 1/8`) meet every other hypothesis, and the conclusion is false.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.ShiftCutSelection

open Set
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

/-! ### Two-piece curves -/

/-- `min (b + s q) (k (1 - q))`. -/
noncomputable def kink (b s k q : ℝ) : ℝ := min (b + s * q) (k * (1 - q))

section Kink

variable {b s k a : ℝ}

private lemma affine_concave (c d : ℝ) : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => c + d * q) :=
  ⟨convex_Icc 0 1, fun x _ y _ u v _ _ huv => le_of_eq (by
    simp only [smul_eq_mul]
    have : v = 1 - u := by linarith
    subst this; ring)⟩

lemma kink_concave : ConcaveOn ℝ (Icc 0 1) (kink b s k) := by
  refine ((affine_concave b s).inf (affine_concave k (-k))).congr fun q _ => ?_
  change min (b + s * q) (k + -k * q) = min (b + s * q) (k * (1 - q))
  congr 1; ring

lemma kink_cont : ContinuousOn (kink b s k) (Icc 0 1) := by unfold kink; fun_prop

lemma kink_left (hsk : 0 < s + k) (ha : a * (s + k) = k - b) {q : ℝ} (hq : q ≤ a) :
    kink b s k q = b + s * q :=
  min_eq_left (by nlinarith)

lemma kink_right (hsk : 0 < s + k) (ha : a * (s + k) = k - b) {q : ℝ} (hq : a ≤ q) :
    kink b s k q = k * (1 - q) :=
  min_eq_right (by nlinarith)

lemma kink_mono (hs : 0 ≤ s) (hsk : 0 < s + k) (ha : a * (s + k) = k - b) :
    MonotoneOn (kink b s k) (Icc 0 a) := by
  intro x hx y hy hxy
  rw [kink_left hsk ha hx.2, kink_left hsk ha hy.2]
  nlinarith

lemma kink_lin (hsk : 0 < s + k) (ha : a * (s + k) = k - b) (ha1 : a < 1) :
    ∀ q ∈ Icc a 1, kink b s k q = kink b s k a * (1 - q) / (1 - a) := by
  intro q hq
  rw [kink_right hsk ha hq.1, kink_right hsk ha le_rfl]
  have : 1 - a ≠ 0 := by linarith
  field_simp

lemma kink_hyps (hs : 0 ≤ s) (hsk : 0 < s + k) (ha : a * (s + k) = k - b) (hb : 0 ≤ b)
    (hk : 0 ≤ k) (ha0 : 0 < a) (ha1 : a < 1) (hv : a < kink b s k a) :
    ConcaveOn ℝ (Icc 0 1) (kink b s k) ∧ ContinuousOn (kink b s k) (Icc 0 1) ∧
      0 ≤ kink b s k 0 ∧ 0 < a ∧ a < 1 ∧ MonotoneOn (kink b s k) (Icc 0 a) ∧
      (∀ q ∈ Icc a 1, kink b s k q = kink b s k a * (1 - q) / (1 - a)) ∧
      a < kink b s k a :=
  ⟨kink_concave, kink_cont, le_min (by linarith) (by linarith), ha0, ha1,
    kink_mono hs hsk ha, kink_lin hsk ha ha1, hv⟩

end Kink

/-! ### A computed cut, heterogeneous buyers -/

/-- Buyer `0`: `min (3q) (1 - q)`, knot `1/4`. Buyer `1`: `min (2q) (1 - q)`, knot `1/3`. -/
noncomputable def het : Fin 2 → ℝ → ℝ := ![kink 0 3 1, kink 0 2 1]

/-- The knots. -/
noncomputable def hetA : Fin 2 → ℝ := ![1 / 4, 1 / 3]

lemma het_hyps :
    (∀ i, ConcaveOn ℝ (Icc 0 1) (het i)) ∧ (∀ i, ContinuousOn (het i) (Icc 0 1)) ∧
      (∀ i, 0 ≤ het i 0) ∧ (∀ i, 0 < hetA i) ∧ (∀ i, hetA i < 1) ∧
      (∀ i, MonotoneOn (het i) (Icc 0 (hetA i))) ∧
      (∀ i, ∀ q ∈ Icc (hetA i) 1, het i q = het i (hetA i) * (1 - q) / (1 - hetA i)) ∧
      (∀ i, hetA i < het i (hetA i)) := by
  have hyps0 := kink_hyps (b := 0) (s := 3) (k := 1) (a := 1 / 4) (by norm_num)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by rw [kink_left (by norm_num) (by norm_num) le_rfl]; norm_num)
  have hyps1 := kink_hyps (b := 0) (s := 2) (k := 1) (a := 1 / 3) (by norm_num)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by rw [kink_left (by norm_num) (by norm_num) le_rfl]; norm_num)
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
    fun i => ?_, fun i => ?_⟩ <;> fin_cases i
  exacts [hyps0.1, hyps1.1, hyps0.2.1, hyps1.2.1, hyps0.2.2.1, hyps1.2.2.1, hyps0.2.2.2.1,
    hyps1.2.2.2.1, hyps0.2.2.2.2.1, hyps1.2.2.2.2.1, hyps0.2.2.2.2.2.1, hyps1.2.2.2.2.2.1,
    hyps0.2.2.2.2.2.2.1, hyps1.2.2.2.2.2.2.1, hyps0.2.2.2.2.2.2.2, hyps1.2.2.2.2.2.2.2]

private lemma het0 {q : ℝ} (hq : q ≤ 1 / 4) : het 0 q = 3 * q := by
  change kink 0 3 1 q = 3 * q
  rw [kink_left (by norm_num) (by norm_num) hq]; ring

private lemma het1 {q : ℝ} (hq : q ≤ 1 / 3) : het 1 q = 2 * q := by
  change kink 0 2 1 q = 2 * q
  rw [kink_left (by norm_num) (by norm_num) hq]; ring

/-- **Computed cuts from `exists_cuts` for the heterogeneous instance.** The returned constraints
give `θ = 2` and `z = (1/4, 3/40)`. -/
theorem het_forced : ∃ θ : ℝ, θ = 2 ∧ ∃ z : Fin 2 → ℝ, z 0 = 1 / 4 ∧ z 1 = 3 / 40 ∧
    1 / 10 + ∑ i, het i (z i) = 1 := by
  obtain ⟨hr, hc, h0, ha0, ha1, hmono, hlin, hv⟩ := het_hyps
  have hlow : (1 / 10 : ℝ) + ∑ i, het i 0 ≤ 1 := by
    rw [Fin.sum_univ_two, het0 (by norm_num), het1 (by norm_num)]; norm_num
  have hhigh : 1 ≤ (1 / 10 : ℝ) + ∑ i, het i (hetA i) := by
    rw [Fin.sum_univ_two]; simp only [hetA, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [het0 le_rfl, het1 le_rfl]; norm_num
  rcases exists_cuts hr hc h0 ha0 ha1 hmono hlin hv hlow hhigh with
    hz0 | ⟨θ, hθ1, z, hz, hsum, hsell, hpeak, -⟩
  · rw [Fin.sum_univ_two, het0 (by norm_num), het1 (by norm_num)] at hz0; norm_num at hz0
  · have hz0 := hz 0; have hz1 := hz 1
    simp only [hetA, Matrix.cons_val_zero, Matrix.cons_val_one] at hz0 hz1
    have hsum' := hsum
    rw [Fin.sum_univ_two, het0 hz0.2, het1 hz1.2] at hsum
    have hs0 := hsell 0; have hs1 := hsell 1
    rw [het0 hz0.2] at hs0; rw [het1 hz1.2] at hs1
    have hp0 := hpeak 0; have hp1 := hpeak 1
    simp only [hetA, Matrix.cons_val_zero, Matrix.cons_val_one] at hp0 hp1
    rw [het0 le_rfl] at hp0; rw [het1 le_rfl] at hp1
    have hz0eq : z 0 = 1 / 4 := by
      by_contra hne
      have h3 : 3 ≤ θ := by have := hp0 (lt_of_le_of_ne hz0.2 hne); norm_num at this; exact this
      have : z 1 = 0 := by nlinarith
      linarith
    have hz1eq : z 1 = 3 / 40 := by rw [hz0eq] at hsum; linarith
    have h2 : 2 ≤ θ := by
      have := hp1 (by rw [hz1eq]; norm_num); norm_num at this; exact this
    have h2' : θ ≤ 2 := by rw [hz1eq] at hs1; nlinarith
    exact ⟨θ, le_antisymm h2' h2, z, hz0eq, hz1eq, hsum'⟩

/-- The same witness, checked directly against the second alternative. -/
example : let z : Fin 2 → ℝ := ![1 / 4, 3 / 40]
    (∀ i, 0 ≤ z i ∧ z i ≤ hetA i) ∧ 1 / 10 + ∑ i, het i (z i) = 1 ∧
      (∀ i, 2 * z i ≤ het i (z i)) ∧ (∀ i, z i < hetA i → het i (hetA i) / hetA i ≤ 2) ∧
      (∀ i, ∀ w ∈ Icc (z i) (hetA i), het i w - het i (z i) ≤ 2 * (w - z i)) := by
  intro z
  refine ⟨fun i => ?_, ?_, fun i => ?_, fun i hi => ?_, fun i w hw => ?_⟩
  · fin_cases i <;> norm_num [z, hetA]
  · rw [Fin.sum_univ_two]; simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [het0 le_rfl, het1 (by norm_num)]; norm_num
  · fin_cases i <;> simp only [z, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    · rw [het0 le_rfl]; norm_num
    · rw [het1 (by norm_num)]
  · fin_cases i <;> simp only [z, hetA, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hi ⊢
    · norm_num at hi
    · rw [het1 le_rfl]; norm_num
  · fin_cases i <;> simp only [z, hetA, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hw ⊢
    · rw [le_antisymm hw.2 hw.1]; norm_num
    · rw [het1 hw.2, het1 (by norm_num)]; linarith

/-- The second buyer's selling quantiles around the threshold: `1/3` at `θ = 2`, `0` at `3`.
The cut `3/40` lies strictly between them. -/
example : sellQuantile (het 1) 2 = 1 / 3 ∧ sellQuantile (het 1) 3 = 0 := by
  change sellQuantile (kink 0 2 1) 2 = 1 / 3 ∧ sellQuantile (kink 0 2 1) 3 = 0
  have e2 : sellSet (kink 0 2 1) 2 = Icc 0 (1 / 3) := by
    ext q
    simp only [sellSet, mem_ofPred_eq, mem_Icc, kink]
    constructor
    · rintro ⟨⟨hq0, -⟩, h⟩
      exact ⟨hq0, by linarith [h.trans (min_le_right _ _)]⟩
    · rintro ⟨hq0, hq⟩
      exact ⟨⟨hq0, by linarith⟩, le_min (by linarith) (by linarith)⟩
  have e3 : sellSet (kink 0 2 1) 3 = Icc 0 0 := by
    ext q
    simp only [sellSet, mem_ofPred_eq, mem_Icc, kink]
    constructor
    · rintro ⟨⟨hq0, -⟩, h⟩
      exact ⟨hq0, by linarith [h.trans (min_le_left _ _)]⟩
    · rintro ⟨hq0, hq⟩
      exact ⟨⟨hq0, by linarith⟩, le_min (by linarith) (by linarith)⟩
  exact ⟨by rw [sellQuantile, e2, csSup_Icc (by norm_num)],
    by rw [sellQuantile, e3, csSup_Icc le_rfl]⟩

/-! ### Both alternatives at once -/

example : (1 : ℝ) + ∑ _i : Fin 1, kink 0 2 1 0 = 1 ∧
    ∃ θ : ℝ, 1 < θ ∧ ∃ z : Fin 1 → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1 / 3) ∧
      1 + ∑ i, kink 0 2 1 (z i) = 1 ∧ (∀ i, θ * z i ≤ kink 0 2 1 (z i)) ∧
      (∀ i, z i < 1 / 3 → kink 0 2 1 (1 / 3) / (1 / 3) ≤ θ) ∧
      (∀ i, ∀ w ∈ Icc (z i) (1 / 3), kink 0 2 1 w - kink 0 2 1 (z i) ≤ θ * (w - z i)) := by
  have hl : ∀ {q : ℝ}, q ≤ 1 / 3 → kink 0 2 1 q = 2 * q := fun hq => by
    rw [kink_left (by norm_num) (by norm_num) hq]; ring
  refine ⟨by rw [Fin.sum_univ_one, hl (by norm_num)]; norm_num, 2, by norm_num, fun _ => 0,
    fun _ => ⟨le_rfl, by norm_num⟩, by rw [Fin.sum_univ_one, hl (by norm_num)]; norm_num,
    fun _ => by rw [hl (by norm_num)],
    fun _ _ => by rw [hl le_rfl]; norm_num,
    fun _ w hw => by rw [hl hw.2, hl (by norm_num)]; linarith⟩

/-! ### The first alternative without the second -/

/-- `min (1/2 + √q) ((4/3)(1 - q))`, knot `1/4`. -/
noncomputable def root (q : ℝ) : ℝ := min (1 / 2 + √q) (4 / 3 * (1 - q))

private lemma sqrt_quarter : √(1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma root_left {q : ℝ} (hq : q ≤ 1 / 4) : root q = 1 / 2 + √q := by
  have : √q ≤ 1 / 2 := by rw [← sqrt_quarter]; exact Real.sqrt_le_sqrt hq
  exact min_eq_left (by linarith)

private lemma root_right {q : ℝ} (hq : 1 / 4 ≤ q) : root q = 4 / 3 * (1 - q) := by
  have : 1 / 2 ≤ √q := by rw [← sqrt_quarter]; exact Real.sqrt_le_sqrt hq
  exact min_eq_right (by linarith)

lemma root_hyps : ConcaveOn ℝ (Icc 0 1) root ∧ ContinuousOn root (Icc 0 1) ∧ 0 ≤ root 0 ∧
    MonotoneOn root (Icc 0 (1 / 4)) ∧
    (∀ q ∈ Icc (1 / 4 : ℝ) 1, root q = root (1 / 4) * (1 - q) / (1 - 1 / 4)) ∧
    (1 / 4 : ℝ) < root (1 / 4) := by
  have hsq : ConcaveOn ℝ (Icc 0 1) fun q : ℝ => 1 / 2 + √q :=
    (concaveOn_const _ (convex_Icc 0 1)).add
      (Real.strictConcaveOn_sqrt.concaveOn.subset Icc_subset_Ici_self (convex_Icc 0 1))
  have hlin : ConcaveOn ℝ (Icc 0 1) fun q : ℝ => 4 / 3 * (1 - q) :=
    (affine_concave (4 / 3) (-4 / 3)).congr fun q _ => by ring
  have hr4 : root (1 / 4) = 1 := by rw [root_right le_rfl]; norm_num
  refine ⟨hsq.inf hlin, by unfold root; fun_prop, by rw [root_left (by norm_num)]; simp,
    fun x hx y hy hxy => ?_, fun q hq => ?_, by rw [hr4]; norm_num⟩
  · rw [root_left hx.2, root_left hy.2]
    linarith [Real.sqrt_le_sqrt hxy]
  · rw [root_right hq.1, hr4]; ring

/-- All hypotheses of `exists_cuts` hold with `r₀ = 1/2`, and so does the first alternative. -/
example : (1 / 2 : ℝ) + ∑ _i : Fin 1, root 0 = 1 := by
  rw [Fin.sum_univ_one, root_left (by norm_num)]; simp; norm_num

/-- **No threshold and cut satisfy the second alternative.** The only cut with
`1/2 + r(z) = 1` is `z = 0`. At `w = 1/(4θ²)` the chord from `0` has
`r(w) - r(0) = 1/(2θ) > θ w = 1/(4θ)`. -/
theorem root_no_cut : ¬ ∃ θ : ℝ, 1 < θ ∧ ∃ z : Fin 1 → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1 / 4) ∧
    1 / 2 + ∑ i, root (z i) = 1 ∧
    (∀ i, ∀ w ∈ Icc (z i) (1 / 4), root w - root (z i) ≤ θ * (w - z i)) := by
  rintro ⟨θ, hθ, z, hz, hsum, hw⟩
  rw [Fin.sum_univ_one, root_left (hz 0).2] at hsum
  have hz0 : z 0 = 0 := by
    have : √(z 0) = 0 := by linarith
    exact (Real.sqrt_eq_zero (hz 0).1).1 this
  have hθ0 : 0 < θ := by linarith
  set w := 1 / (4 * θ ^ 2)
  have hw0 : 0 ≤ w := by positivity
  have hw4 : w ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hsw : √w = 1 / (2 * θ) := by
    rw [show w = (1 / (2 * θ)) ^ 2 by simp only [w]; field_simp; ring,
      Real.sqrt_sq (by positivity)]
  have h := hw 0 w ⟨by rw [hz0]; exact hw0, hw4⟩
  rw [hz0, root_left hw4, root_left (by norm_num), hsw, Real.sqrt_zero] at h
  have : θ * (w - 0) = 1 / (4 * θ) := by simp only [w]; field_simp; ring
  rw [this] at h
  have : 1 / (4 * θ) < 1 / 2 + 1 / (2 * θ) - (1 / 2 + 0) := by
    rw [add_zero, add_sub_cancel_left, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-! ### The threshold is not unique -/

example : ∀ θ ∈ ({3 / 2, 2} : Set ℝ), 1 < θ ∧ (1 / 3 : ℝ) + ∑ _i : Fin 1, kink 0 2 1 (1 / 3) = 1 ∧
    θ * (1 / 3) ≤ kink 0 2 1 (1 / 3) ∧
    ∀ w ∈ Icc (1 / 3 : ℝ) (1 / 3), kink 0 2 1 w - kink 0 2 1 (1 / 3) ≤ θ * (w - 1 / 3) := by
  have hl : kink 0 2 1 (1 / 3) = 2 / 3 := by
    rw [kink_left (by norm_num) (by norm_num) le_rfl]; norm_num
  rintro θ (rfl | rfl) <;>
    refine ⟨by norm_num, by rw [Fin.sum_univ_one, hl]; norm_num, by rw [hl]; norm_num,
      fun w hw => ?_⟩ <;> rw [le_antisymm hw.2 hw.1] <;> norm_num

-- `θ = 5/2` fails the selling condition at the cut `1/3`.
example : ¬ (5 / 2 : ℝ) * (1 / 3) ≤ kink 0 2 1 (1 / 3) := by
  rw [kink_left (by norm_num) (by norm_num) le_rfl]; norm_num

/-! ### The cuts are not unique -/

example : ∀ z : Fin 2 → ℝ, z = ![1 / 6, 1 / 6] ∨ z = ![1 / 3, 0] →
    (∀ i, 0 ≤ z i ∧ z i ≤ 1 / 3) ∧ (1 / 3 : ℝ) + ∑ i, kink 0 2 1 (z i) = 1 ∧
      (∀ i, 2 * z i ≤ kink 0 2 1 (z i)) ∧ (∀ i, z i < 1 / 3 → kink 0 2 1 (1 / 3) / (1 / 3) ≤ 2) ∧
      (∀ i, ∀ w ∈ Icc (z i) (1 / 3), kink 0 2 1 w - kink 0 2 1 (z i) ≤ 2 * (w - z i)) := by
  have hl : ∀ {q : ℝ}, q ≤ 1 / 3 → kink 0 2 1 q = 2 * q := fun hq => by
    rw [kink_left (by norm_num) (by norm_num) hq]; ring
  have hb : ∀ z : Fin 2 → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1 / 3) → z 0 + z 1 = 1 / 3 →
      (∀ i, 0 ≤ z i ∧ z i ≤ 1 / 3) ∧ (1 / 3 : ℝ) + ∑ i, kink 0 2 1 (z i) = 1 ∧
      (∀ i, 2 * z i ≤ kink 0 2 1 (z i)) ∧ (∀ i, z i < 1 / 3 → kink 0 2 1 (1 / 3) / (1 / 3) ≤ 2) ∧
      (∀ i, ∀ w ∈ Icc (z i) (1 / 3), kink 0 2 1 w - kink 0 2 1 (z i) ≤ 2 * (w - z i)) :=
    fun z hz hs => ⟨hz, by rw [Fin.sum_univ_two, hl (hz 0).2, hl (hz 1).2]; linarith,
      fun i => by rw [hl (hz i).2], fun _ _ => by rw [hl le_rfl]; norm_num,
      fun i w hw => by rw [hl hw.2, hl (hz i).2]; linarith⟩
  rintro z (rfl | rfl)
  · exact hb _ (fun i => by fin_cases i <;> norm_num) (by norm_num)
  · exact hb _ (fun i => by fin_cases i <;> norm_num) (by norm_num)

/-! ### `r₀` is any real -/

/-- With `r₀ = -1/2` and two buyers `min (3q) (1 - q)`, the theorem applies; the first
alternative fails, and every cut of the second is the knot `1/4`. -/
example : ∃ θ : ℝ, 1 < θ ∧ ∃ z : Fin 2 → ℝ, z = (fun _ => 1 / 4) ∧
    -1 / 2 + ∑ i, kink 0 3 1 (z i) = 1 := by
  have ha : (1 / 4 : ℝ) * (3 + 1) = 1 - 0 := by norm_num
  have hl : ∀ {q : ℝ}, q ≤ 1 / 4 → kink 0 3 1 q = 3 * q := fun hq => by
    rw [kink_left (by norm_num) ha hq]; ring
  rcases exists_cuts (r := fun _ : Fin 2 => kink 0 3 1) (a := fun _ => 1 / 4) (r₀ := -1 / 2)
    (fun _ => kink_concave) (fun _ => kink_cont) (fun _ => by rw [hl (by norm_num)]; norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => kink_mono (by norm_num) (by norm_num) ha)
    (fun _ => kink_lin (by norm_num) ha (by norm_num)) (fun _ => by rw [hl le_rfl]; norm_num)
    (by rw [Fin.sum_univ_two, hl (by norm_num)]; norm_num)
    (by rw [Fin.sum_univ_two, hl le_rfl]; norm_num) with
      h0 | ⟨θ, hθ, z, hz, hsum, -⟩
  · rw [Fin.sum_univ_two, hl (by norm_num)] at h0; norm_num at h0
  · have hsum' := hsum
    rw [Fin.sum_univ_two, hl (hz 0).2, hl (hz 1).2] at hsum
    refine ⟨θ, hθ, z, funext fun i => ?_, hsum'⟩
    fin_cases i
    · show z 0 = 1 / 4; linarith [(hz 0).2, (hz 1).2]
    · show z 1 = 1 / 4; linarith [(hz 0).2, (hz 1).2]

/-! ### The empty family -/

example (r₀ : ℝ) (hlow : r₀ + ∑ i : Fin 0, (fun _ => (0 : ℝ)) i ≤ 1)
    (hhigh : 1 ≤ r₀ + ∑ i : Fin 0, (fun _ => (0 : ℝ)) i) : r₀ = 1 := by
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hlow hhigh
  linarith

example : (1 : ℝ) + ∑ i : Fin 0, (fun (_ : Fin 0) (q : ℝ) => q) i 0 = 1 ∨ True := by
  rcases exists_cuts (r := fun (_ : Fin 0) (q : ℝ) => q) (a := fun _ => 1 / 2) (r₀ := 1)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (by simp)
    (by simp) with h | h
  · exact Or.inl h
  · exact Or.inr trivial

/-! ### The knot need not be the smallest maximizer -/

/-- `min (min (4q) (3/4)) ((3/2)(1 - q))`, knot `1/2`, flat on `[3/16, 1/2]`. -/
noncomputable def flat (q : ℝ) : ℝ := min (min (4 * q) (3 / 4)) (3 / 2 * (1 - q))

private lemma flat_left {q : ℝ} (hq : q ≤ 1 / 2) : flat q = min (4 * q) (3 / 4) :=
  min_eq_left ((min_le_right _ _).trans (by linarith))

private lemma flat_right {q : ℝ} (hq : 1 / 2 ≤ q) : flat q = 3 / 2 * (1 - q) := by
  unfold flat
  rw [min_eq_right (by linarith : (3 / 4 : ℝ) ≤ 4 * q), min_eq_right (by linarith)]

example : ConcaveOn ℝ (Icc 0 1) flat ∧ ContinuousOn flat (Icc 0 1) ∧ 0 ≤ flat 0 ∧
    MonotoneOn flat (Icc 0 (1 / 2)) ∧
    (∀ q ∈ Icc (1 / 2 : ℝ) 1, flat q = flat (1 / 2) * (1 - q) / (1 - 1 / 2)) ∧
    (1 / 2 : ℝ) < flat (1 / 2) ∧
    -- the peak is attained at `3/16 < 1/2`, with price `4` there and `3/2` at the knot
    flat (3 / 16) = flat (1 / 2) ∧ flat (3 / 16) / (3 / 16) = 4 ∧
      flat (1 / 2) / (1 / 2) = 3 / 2 := by
  have h4 : ConcaveOn ℝ (Icc 0 1) fun q : ℝ => 4 * q :=
    (affine_concave 0 4).congr fun q _ => by ring
  have hc : ConcaveOn ℝ (Icc 0 1) fun _ : ℝ => (3 / 4 : ℝ) := concaveOn_const _ (convex_Icc 0 1)
  have hl : ConcaveOn ℝ (Icc 0 1) fun q : ℝ => 3 / 2 * (1 - q) :=
    (affine_concave (3 / 2) (-3 / 2)).congr fun q _ => by ring
  have hhalf : flat (1 / 2) = 3 / 4 := by rw [flat_right le_rfl]; norm_num
  refine ⟨(h4.inf hc).inf hl, by unfold flat; fun_prop, by rw [flat_left (by norm_num)]; norm_num,
    fun x hx y hy hxy => ?_, fun q hq => ?_, by rw [hhalf]; norm_num, ?_, ?_, ?_⟩
  · rw [flat_left hx.2, flat_left hy.2]
    exact min_le_min (by linarith) le_rfl
  · rw [flat_right hq.1, hhalf]; ring
  · rw [hhalf, flat_left (by norm_num)]; norm_num
  · rw [flat_left (by norm_num)]; norm_num
  · rw [hhalf]; norm_num

/-! ### Each normalization is needed -/

/-- Without `1 ≤ r₀ + ∑ rᵢ(aᵢ)`: `r₀ = 0` and one buyer `min (2q) (1 - q)` (`0 + 2/3 < 1`). -/
example : ¬ ((0 : ℝ) + ∑ _i : Fin 1, kink 0 2 1 0 = 1 ∨
    ∃ θ : ℝ, 1 < θ ∧ ∃ z : Fin 1 → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1 / 3) ∧
      0 + ∑ i, kink 0 2 1 (z i) = 1) := by
  have hl : ∀ {q : ℝ}, q ≤ 1 / 3 → kink 0 2 1 q = 2 * q := fun hq => by
    rw [kink_left (by norm_num) (by norm_num) hq]; ring
  rintro (h | ⟨θ, -, z, hz, hsum⟩)
  · rw [Fin.sum_univ_one, hl (by norm_num)] at h; norm_num at h
  · rw [Fin.sum_univ_one, hl (hz 0).2] at hsum; linarith [(hz 0).2]

/-- Without `r₀ + ∑ rᵢ(0) ≤ 1`: `r₀ = 1/2` and one buyer `min (3/4 + q) (1 - q)` (`a = 1/8`),
which meets the curve hypotheses, with `1/2 + 3/4 > 1`. -/
example : MonotoneOn (kink (3 / 4) 1 1) (Icc 0 (1 / 8)) ∧
    (∀ q ∈ Icc (1 / 8 : ℝ) 1,
      kink (3 / 4) 1 1 q = kink (3 / 4) 1 1 (1 / 8) * (1 - q) / (1 - 1 / 8)) ∧
    (1 / 8 : ℝ) < kink (3 / 4) 1 1 (1 / 8) ∧
    ¬ ((1 / 2 : ℝ) + ∑ _i : Fin 1, kink (3 / 4) 1 1 0 = 1 ∨
      ∃ θ : ℝ, 1 < θ ∧ ∃ z : Fin 1 → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1 / 8) ∧
        1 / 2 + ∑ i, kink (3 / 4) 1 1 (z i) = 1) := by
  have ha : (1 / 8 : ℝ) * (1 + 1) = 1 - 3 / 4 := by norm_num
  have hl : ∀ {q : ℝ}, q ≤ 1 / 8 → kink (3 / 4) 1 1 q = 3 / 4 + q := fun hq => by
    rw [kink_left (by norm_num) ha hq]; ring
  refine ⟨kink_mono (by norm_num) (by norm_num) ha, kink_lin (by norm_num) ha (by norm_num),
    by rw [hl le_rfl]; norm_num, ?_⟩
  rintro (h | ⟨θ, -, z, hz, hsum⟩)
  · rw [Fin.sum_univ_one, hl (by norm_num)] at h; norm_num at h
  · rw [Fin.sum_univ_one, hl (hz 0).2] at hsum; linarith [(hz 0).1]

/-! ### Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.exists_cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_cuts

-- The tent with knot 1/2 and knot price exactly one cannot supply a cut with price above one.
example : ¬ ∃ θ z : ℝ, 1 < θ ∧ 3 / 4 + min z (1 - z) = 1 ∧ θ * z ≤ min z (1 - z) := by
  rintro ⟨θ, z, hθ, he, hz⟩
  have hmin : min z (1 - z) ≤ z := min_le_left _ _
  have hpos : 0 < z := by linarith
  nlinarith [mul_pos (sub_pos.mpr hθ) hpos]

end MathlibExtTest.GameTheory.MechanismDesign.ShiftCutSelection
