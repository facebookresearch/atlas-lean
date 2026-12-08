/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Probability.ConditionalProbability
public import MathlibExt.NumberTheory.ZeckendorfOdometer
import MathlibExt.NumberTheory.ZeckendorfRenewal
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Conditional probability that prescribed later digits vanish

The theorem `zeckOdometer_invariant_measure_cond_zeros` bounds, for an invariant probability
measure `μ` of the Zeckendorf odometer carried by the Zeckendorf-adic integers, the conditional
probability that the digits at prescribed indices `k₁, …, k_ℓ`, with `2 ≤ k₀ < k₁ < ⋯ < k_ℓ`,
all vanish, given an event `A` of positive measure that depends only on the digits of indices
`2, …, k₀` and forces digit `k₀` to vanish.

Write `q = μ {x | x 2 = 0}`. Odometer invariance applied to the events `{x₂ = 1}` and
`{x₂ = 0, x₃ = 1}`, together with the renewal property
`zeckOdometer_invariant_measure_renewal`, gives `q² + q = 1`, so `q = 1/φ`, and
`μ {x₂ = x₃ = 0} = q²`. Given a cylinder fixing the digits of indices `2, …, n` and ending in a
zero at index `n`, the digit of index `n + 1` therefore vanishes with conditional probability
`q`: for `n = 2` by the law of `x₂, x₃`, and for `n ≥ 3` by the renewal property. Summing over
these cylinders, the same holds for every event that depends only on the digits of indices
`2, …, n` and forces a zero at index `n`. Splitting on the digit at index `n + 1` (a one there
forces a zero at `n + 2`), induction on the gap `j ≥ 1` shows that the digit at `n + j` vanishes
with conditional probability between `q = 1/φ` and `2q² = 2/φ²`. Induction on `ℓ` multiplies
these bounds.

## References

* Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
  An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
  (2024), Article 24.3.2, Proposition 21.
-/

namespace MetaMathlibExt

open MeasureTheory

namespace zeckOdometer_invariant_measure_cond_zeros

private lemma measurableSet_digit (i : ℕ) (b : Bool) :
    MeasurableSet {x : ℕ → Bool | x i = b} :=
  measurableSet_eq_fun (measurable_pi_apply i) measurable_const

/-- The digits of indices `2, …, n`. -/
private def proj (n : ℕ) (x : ℕ → Bool) : Fin (n - 1) → Bool := fun i => x (i + 2)

private lemma measurable_proj (n : ℕ) : Measurable (proj n) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

private lemma proj_eq_iff {n : ℕ} {x y : ℕ → Bool} :
    proj n x = proj n y ↔ ∀ i, 2 ≤ i → i ≤ n → x i = y i := by
  constructor
  · intro h i h2 hn
    have := congrFun h ⟨i - 2, by omega⟩
    simpa [proj, Nat.sub_add_cancel h2] using this
  · intro h
    funext i
    exact h _ (by omega) (by have := i.2; omega)

private lemma cyl_eq_preimage (n : ℕ) (a : ℕ → Bool) :
    {x : ℕ → Bool | ∀ i, 2 ≤ i → i ≤ n → x i = a i} = proj n ⁻¹' {proj n a} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, proj_eq_iff]

private lemma measurableSet_of_dep {n : ℕ} {A : Set (ℕ → Bool)}
    (hA : ∀ x y, (∀ i, 2 ≤ i → i ≤ n → x i = y i) → x ∈ A → y ∈ A) : MeasurableSet A := by
  have : A = proj n ⁻¹' (proj n '' A) := by
    ext y
    refine ⟨fun hy => ⟨y, hy, rfl⟩, ?_⟩
    rintro ⟨x, hx, he⟩
    exact hA x y (proj_eq_iff.mp he) hx
  rw [this]
  exact measurable_proj n (Set.toFinite _).measurableSet

variable {μ : Measure (ℕ → Bool)} [IsProbabilityMeasure μ]

/-- The renewal property after a prefix ending in a zero at index `k + 1`, for the next digit. -/
private lemma renew (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ) {k : ℕ}
    (hk : 2 ≤ k) {y : ℕ → Bool} (hy : y ∈ zeckAdic) :
    μ ({x | x (k + 1) = false ∧ ∀ i, 2 ≤ i → i ≤ k → x i = y i} ∩ {x | x (k + 2) = false}) =
      μ {x | x 2 = false} * μ {x | x (k + 1) = false ∧ ∀ i, 2 ≤ i → i ≤ k → x i = y i} := by
  have hz : (fun _ => false : ℕ → Bool) ∈ zeckAdic := ⟨rfl, rfl, fun _ => Or.inl rfl⟩
  have h := (zeckOdometer_invariant_measure_renewal μ hX hT (ℓ₀ := 2) hk hy hz).1
  have e₁ : {x : ℕ → Bool | ∀ i, 2 ≤ i → i ≤ 2 → x (i + k) = false} =
      {x | x (k + 2) = false} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      simpa [Nat.add_comm] using h 2 le_rfl le_rfl
    · intro h i h₁ h₂
      obtain rfl : i = 2 := by omega
      simpa [Nat.add_comm] using h
  have e₂ : {x : ℕ → Bool | ∀ i, 2 ≤ i → i ≤ 2 → x i = false} = {x | x 2 = false} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · exact fun h => h 2 le_rfl le_rfl
    · intro h i h₁ h₂
      obtain rfl : i = 2 := by omega
      exact h
  have hs : MeasurableSet {x : ℕ → Bool | x (k + 1) = false ∧ ∀ i, 2 ≤ i → i ≤ k → x i = y i} := by
    rw [Set.ofPred_and]
    refine (measurableSet_digit _ _).inter ?_
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => measurableSet_digit _ _
  simp only [e₁, e₂] at h
  rw [← h, ProbabilityTheory.cond_mul_eq_inter hs]

/-- The law of the digits at indices `2` and `3`. -/
private lemma basic (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ) :
    μ.real ({x | x 2 = false} ∩ {x | x 3 = false}) = μ.real {x | x 2 = false} ^ 2 ∧
      μ.real {x | x 2 = false} ^ 2 + μ.real {x | x 2 = false} = 1 := by
  have hae : ∀ᵐ x ∂μ, x ∈ zeckAdic := ae_iff.mpr hX
  have h2iff (x : ℕ → Bool) : zeckOdometer x 2 = true ↔ x 2 = false ∧ x 3 = false := by
    rw [zeckOdometer_apply_eq_true_iff]
    constructor
    · rintro (⟨⟨-, h2, h3⟩, -⟩ | ⟨-, i, hi, hi2, -⟩)
      · exact ⟨h2, h3⟩
      · omega
    · rintro ⟨h2, h3⟩
      exact Or.inl ⟨⟨le_rfl, h2, h3⟩, fun i hi h => by omega⟩
  have hpre₁ : zeckOdometer ⁻¹' {x | x 2 = true} = {x | x 2 = false} ∩ {x | x 3 = false} := by
    ext x
    exact h2iff x
  have hpre₂ : zeckOdometer ⁻¹' ({x | x 2 = false} ∩ {x | x 3 = true}) =
      {x | x 2 = true} ∩ ({x | x 3 = false} ∩ {x | x 4 = false}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [← Bool.not_eq_true, h2iff, zeckOdometer_apply_eq_true_iff]
    have hall : (∀ i < 3, ¬(2 ≤ i ∧ x i = false ∧ x (i + 1) = false)) ↔
        ¬(x 2 = false ∧ x 3 = false) := by
      constructor
      · exact fun h => h 2 (by omega) ∘ fun h' => ⟨le_rfl, h'⟩
      · intro h i hi hi'
        obtain rfl : i = 2 := by omega
        exact h hi'.2
    have hex : (∃ i < 3, 2 ≤ i ∧ x i = false ∧ x (i + 1) = false) ↔
        (x 2 = false ∧ x 3 = false) := by
      constructor
      · rintro ⟨i, hi, hi2, h⟩
        obtain rfl : i = 2 := by omega
        exact h
      · exact fun h => ⟨2, by omega, le_rfl, h⟩
    rw [hall, hex]
    rcases Bool.eq_false_or_eq_true (x 2) with h2 | h2 <;>
      rcases Bool.eq_false_or_eq_true (x 3) with h3 | h3 <;>
      rcases Bool.eq_false_or_eq_true (x 4) with h4 | h4 <;>
      simp [h2, h3, h4]
  set q := μ.real {x | x 2 = false}
  -- `a`, `b`, `c` are the masses of the digit pairs `00`, `01` and `10` at indices `2, 3`.
  set a := μ.real ({x | x 2 = false} ∩ {x | x 3 = false})
  set b := μ.real ({x | x 2 = false} ∩ {x | x 3 = true})
  set c := μ.real ({x | x 2 = true} ∩ {x | x 3 = false})
  have hab : a + b = q := by
    have h := measureReal_inter_add_sdiff₀ (μ := μ) (s := {x | x 2 = false})
      (measurableSet_digit 3 false).nullMeasurableSet
    have he : {x : ℕ → Bool | x 2 = false} \ {x | x 3 = false} =
        {x | x 2 = false} ∩ {x | x 3 = true} := by
      ext x
      simp
    rwa [he] at h
  have hcompl : μ.real {x | x 2 = true} = 1 - q := by
    have h := measureReal_inter_add_sdiff₀ (μ := μ) (s := Set.univ)
      (measurableSet_digit 2 false).nullMeasurableSet
    have he : Set.univ \ {x : ℕ → Bool | x 2 = false} = {x | x 2 = true} := by
      ext x
      simp
    rw [he, Set.univ_inter, probReal_univ] at h
    change q + _ = 1 at h
    linarith
  have hc : μ.real {x | x 2 = true} = c := by
    apply measureReal_congr
    filter_upwards [hae] with x hx
    have := hx.2.2 2
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨h, this.resolve_left (by simp [h])⟩
    · exact fun h => h.1
  have hinv₁ : μ.real {x | x 2 = true} = a := by
    simp only [a, ← hpre₁, measureReal_def,
      hT.measure_preimage (measurableSet_digit 2 true).nullMeasurableSet]
  have hinv₂ : b = μ.real ({x | x 2 = true} ∩ ({x | x 3 = false} ∩ {x | x 4 = false})) := by
    simp only [b, ← hpre₂, measureReal_def,
      hT.measure_preimage ((measurableSet_digit 2 false).inter
        (measurableSet_digit 3 true)).nullMeasurableSet]
  have hren : μ.real ({x | x 2 = true} ∩ ({x | x 3 = false} ∩ {x | x 4 = false})) = q * c := by
    have hy : (fun i => decide (i = 2) : ℕ → Bool) ∈ zeckAdic := by
      refine ⟨rfl, rfl, fun i => ?_⟩
      by_cases hi : i = 2
      · right
        simp [hi]
      · left
        simp [hi]
    have h := renew hX hT le_rfl hy
    have he : {x : ℕ → Bool | x (2 + 1) = false ∧ ∀ i, 2 ≤ i → i ≤ 2 → x i = decide (i = 2)} =
        {x | x 2 = true} ∩ {x | x 3 = false} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨h3, h2⟩
        exact ⟨by simpa using h2 2 le_rfl le_rfl, h3⟩
      · rintro ⟨h2, h3⟩
        refine ⟨h3, fun i hi hi' => ?_⟩
        obtain rfl : i = 2 := by omega
        simpa using h2
    rw [he, Set.inter_assoc] at h
    simp only [measureReal_def, h, ENNReal.toReal_mul]
    rfl
  refine ⟨?_, ?_⟩ <;> nlinarith

/-- After a cylinder ending in a zero at index `n`, the next digit vanishes with conditional
probability `μ {x | x 2 = false}`. -/
private lemma cyl_step (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)
    {n : ℕ} (hn : 2 ≤ n) {a : ℕ → Bool} (ha : a n = false) :
    μ ({x | ∀ i, 2 ≤ i → i ≤ n → x i = a i} ∩ {x | x (n + 1) = false}) =
      μ {x | x 2 = false} * μ {x | ∀ i, 2 ≤ i → i ≤ n → x i = a i} := by
  set C := {x : ℕ → Bool | ∀ i, 2 ≤ i → i ≤ n → x i = a i}
  by_cases hne : ∃ x₀ ∈ C, x₀ ∈ zeckAdic
  swap
  · push Not at hne
    have h0 : μ C = 0 := measure_mono_null (fun x hx => hne x hx) hX
    rw [h0, mul_zero]
    exact measure_mono_null Set.inter_subset_left h0
  obtain ⟨x₀, hx₀C, hx₀⟩ := hne
  let y : ℕ → Bool := fun i => if i ≤ n then x₀ i else false
  have hy : y ∈ zeckAdic := by
    refine ⟨by simp [y, hx₀.1], by simp [y, show 1 ≤ n by omega, hx₀.2.1], fun i => ?_⟩
    by_cases hi : i + 1 ≤ n
    · simpa [y, hi, show i ≤ n by omega] using hx₀.2.2 i
    · right
      simp [y, hi]
  have hCy : C = {x | ∀ i, 2 ≤ i → i ≤ n → x i = y i} := by
    ext x
    refine forall_congr' fun i => forall_congr' fun h₁ => forall_congr' fun h₂ => ?_
    simp [y, h₂, hx₀C i h₁ h₂]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rcases Nat.lt_or_ge k 2 with hk | hk
  · obtain rfl : k = 1 := by omega
    have hC : C = {x | x 2 = false} := by
      ext x
      simp only [C, Set.mem_ofPred_eq]
      constructor
      · intro h
        simpa [ha] using h 2 le_rfl le_rfl
      · intro h i h₁ h₂
        obtain rfl : i = 2 := by omega
        rw [h, ha]
    rw [hC]
    have h := (basic hX hT).1
    rw [← ofReal_measureReal, h, ENNReal.ofReal_pow measureReal_nonneg, ofReal_measureReal, sq]
  · have hC : C = {x | x (k + 1) = false ∧ ∀ i, 2 ≤ i → i ≤ k → x i = y i} := by
      rw [hCy]
      ext x
      simp only [Set.mem_ofPred_eq]
      have hyk : y (k + 1) = false := by
        simp only [y, le_refl, ite_true]
        exact (hx₀C (k + 1) (by omega) le_rfl).trans ha
      constructor
      · intro h
        exact ⟨(h (k + 1) (by omega) le_rfl).trans hyk, fun i h₁ h₂ => h i h₁ (by omega)⟩
      · rintro ⟨h, h'⟩ i h₁ h₂
        rcases Nat.lt_or_ge i (k + 1) with hi | hi
        · exact h' i h₁ (by omega)
        · obtain rfl : i = k + 1 := by omega
          rw [h, hyk]
    rw [hC]
    exact renew hX hT hk hy

/-- After an event that depends only on the digits of indices `2, …, n` and forces a zero at
index `n`, the next digit vanishes with conditional probability `μ {x | x 2 = false}`. -/
private lemma step (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)
    {n : ℕ} (hn : 2 ≤ n) {A : Set (ℕ → Bool)}
    (hA : ∀ x y, (∀ i, 2 ≤ i → i ≤ n → x i = y i) → x ∈ A → y ∈ A)
    (hA0 : ∀ x ∈ A, x n = false) :
    μ.real (A ∩ {x | x (n + 1) = false}) = μ.real {x | x 2 = false} * μ.real A := by
  classical
  have hmeas (b : Fin (n - 1) → Bool) : MeasurableSet (proj n ⁻¹' {b}) :=
    measurable_proj n (measurableSet_singleton b)
  have hsum (s : Set (ℕ → Bool)) : μ s = ∑ b, μ (proj n ⁻¹' {b} ∩ s) := by
    rw [← Measure.restrict_apply_univ, ← Set.preimage_univ (f := proj n), ← Finset.coe_univ,
      ← sum_measure_preimage_singleton _ fun b _ => hmeas b]
    exact Finset.sum_congr rfl fun b _ => Measure.restrict_apply (hmeas b)
  have hterm : μ (A ∩ {x | x (n + 1) = false}) = μ {x | x 2 = false} * μ A := by
    rw [hsum (A ∩ _), hsum A, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : ∃ a ∈ A, proj n a = b
    · obtain ⟨a, haA, rfl⟩ := hb
      have hc : proj n ⁻¹' {proj n a} ∩ A = {x | ∀ i, 2 ≤ i → i ≤ n → x i = a i} := by
        rw [cyl_eq_preimage]
        refine Set.inter_eq_left.mpr fun x hx => ?_
        exact hA a x (fun i h₁ h₂ => (proj_eq_iff.mp hx i h₁ h₂).symm) haA
      rw [← Set.inter_assoc, hc]
      exact cyl_step hX hT hn (hA0 a haA)
    · have hc : proj n ⁻¹' {b} ∩ A = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hx hxA => hb ⟨x, hxA, hx⟩
      rw [← Set.inter_assoc, hc]
      simp
  simp only [measureReal_def, hterm, ENNReal.toReal_mul]

/-- After an event that depends only on the digits of indices `2, …, n` and forces a zero at
index `n`, the digit of index `n + j`, for `j ≥ 1`, vanishes with conditional probability
between `q` and `2 q²`, where `q = μ {x | x 2 = false}`. -/
private lemma gap (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ) (j : ℕ)
    (hj : 1 ≤ j) : ∀ n, 2 ≤ n → ∀ A : Set (ℕ → Bool),
    (∀ x y, (∀ i, 2 ≤ i → i ≤ n → x i = y i) → x ∈ A → y ∈ A) → (∀ x ∈ A, x n = false) →
    μ.real {x | x 2 = false} * μ.real A ≤ μ.real (A ∩ {x | x (n + j) = false}) ∧
      μ.real (A ∩ {x | x (n + j) = false}) ≤
        2 * μ.real {x | x 2 = false} ^ 2 * μ.real A := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro n hn A hA hA0
  obtain ⟨-, hqq⟩ := basic hX hT
  set q := μ.real {x | x 2 = false}
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hq2 : q ≤ 2 * q ^ 2 := by nlinarith
  have hm : 0 ≤ μ.real A := measureReal_nonneg
  rcases (show j = 1 ∨ 2 ≤ j by omega) with rfl | hj2
  · rw [step hX hT hn hA hA0]
    constructor <;> nlinarith
  have hae : ∀ᵐ x ∂μ, x ∈ zeckAdic := ae_iff.mpr hX
  set A₀ := A ∩ {x | x (n + 1) = false}
  set A₁ := A ∩ {x | x (n + 1) = true} ∩ {x | x (n + 2) = false}
  have hA₀ : ∀ x y, (∀ i, 2 ≤ i → i ≤ n + 1 → x i = y i) → x ∈ A₀ → y ∈ A₀ := by
    rintro x y h ⟨hx, hx'⟩
    refine ⟨hA x y (fun i h₁ h₂ => h i h₁ (by omega)) hx, ?_⟩
    change y (n + 1) = false
    rw [← h (n + 1) (by omega) le_rfl]
    exact hx'
  have hA₁ : ∀ x y, (∀ i, 2 ≤ i → i ≤ n + 2 → x i = y i) → x ∈ A₁ → y ∈ A₁ := by
    rintro x y h ⟨⟨hx, hx'⟩, hx''⟩
    refine ⟨⟨hA x y (fun i h₁ h₂ => h i h₁ (by omega)) hx, ?_⟩, ?_⟩
    · change y (n + 1) = true
      rw [← h (n + 1) (by omega) (by omega)]
      exact hx'
    · change y (n + 2) = false
      rw [← h (n + 2) (by omega) le_rfl]
      exact hx''
  have hmA₀ : μ.real A₀ = q * μ.real A := step hX hT hn hA hA0
  -- A one at index `n + 1` forces a zero at index `n + 2`.
  have hae₁ (T : Set (ℕ → Bool)) :
      (A ∩ T) \ {x | x (n + 1) = false} =ᵐ[μ] A₁ ∩ T := by
    filter_upwards [hae] with x hx
    have := hx.2.2 (n + 1)
    simp only [A₁, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Bool.not_eq_false]
    constructor
    · rintro ⟨⟨h, h'⟩, h''⟩
      exact ⟨⟨⟨h, h''⟩, this.resolve_left (by simp [h''])⟩, h'⟩
    · rintro ⟨⟨⟨h, h''⟩, -⟩, h'⟩
      exact ⟨⟨h, h'⟩, h''⟩
  have hsplit (T : Set (ℕ → Bool)) : μ.real (A ∩ T) = μ.real (A₀ ∩ T) + μ.real (A₁ ∩ T) := by
    have h := measureReal_inter_add_sdiff₀ (μ := μ) (s := A ∩ T)
      (measurableSet_digit (n + 1) false).nullMeasurableSet
    rw [measureReal_congr (hae₁ T)] at h
    rw [← h, Set.inter_right_comm]
  have hmA₁ : μ.real A₁ = (1 - q) * μ.real A := by
    have h := hsplit Set.univ
    simp only [Set.inter_univ] at h
    linarith
  rcases (show j = 2 ∨ 3 ≤ j by omega) with rfl | hj3
  · have h₀ := step hX hT (by omega) hA₀ fun x hx => hx.2
    have h₁ : A₁ ∩ {x | x (n + 2) = false} = A₁ := Set.inter_eq_left.mpr fun x hx => hx.2
    rw [hsplit, h₁, hmA₁, show n + 2 = n + 1 + 1 by rfl, h₀, hmA₀]
    constructor <;> nlinarith
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
  have h₀ := ih (j' + 1) (by omega) (by omega) (n + 1) (by omega) A₀ hA₀ fun x hx => hx.2
  have h₁ := ih j' (by omega) (by omega) (n + 2) (by omega) A₁ hA₁ fun x hx => hx.2
  rw [show n + 1 + (j' + 1) = n + (j' + 2) by omega, hmA₀] at h₀
  rw [show n + 2 + j' = n + (j' + 2) by omega, hmA₁] at h₁
  rw [hsplit]
  constructor <;> nlinarith

end zeckOdometer_invariant_measure_cond_zeros

open zeckOdometer_invariant_measure_cond_zeros in
/-- **Conditional probability that prescribed later digits vanish.** Let
$\mathbb{X} \subseteq \{0,1\}^{\mathbb{N}}$ be the set of Zeckendorf-adic integers (sequences
with $x_0 = x_1 = 0$ and no two consecutive ones), let $T$ be the Zeckendorf odometer, and let
$\varphi$ be the golden ratio. Let $\mu$ be a probability measure on $\{0,1\}^{\mathbb{N}}$ with
$\mu(\mathbb{X}^c) = 0$ that is preserved by $T$. Let $\ell \in \mathbb{N}$ and let
$k_0, \dots, k_\ell$ be natural numbers with $2 \le k_0 < k_1 < \dots < k_\ell$. Let
$A \subseteq \{0,1\}^{\mathbb{N}}$ be a set such that whether $x \in A$ depends only on the digits
$x_2, \dots, x_{k_0}$, with $x_{k_0} = 0$ for every $x \in A$ and $\mu(A) > 0$. Then the event
$E = \{x : x_{k_i} = 0 \text{ for } 1 \le i \le \ell\}$ has conditional probability
$1/\varphi^\ell \le \mu(E \mid A) \le (2/\varphi^2)^\ell$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Proposition 21 (`jis-2024-24.3.2-prop-21`). -/
public theorem zeckOdometer_invariant_measure_cond_zeros (μ : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ] (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)
    {ℓ : ℕ} {k : ℕ → ℕ} (hk0 : 2 ≤ k 0) (hk : ∀ i < ℓ, k i < k (i + 1))
    {A : Set (ℕ → Bool)} (hA : ∀ x y, (∀ i, 2 ≤ i → i ≤ k 0 → x i = y i) → x ∈ A → y ∈ A)
    (hA0 : ∀ x ∈ A, x (k 0) = false) (hApos : μ A ≠ 0) :
    ENNReal.ofReal (1 / Real.goldenRatio ^ ℓ) ≤
        ProbabilityTheory.cond μ A {x | ∀ i, 1 ≤ i → i ≤ ℓ → x (k i) = false} ∧
      ProbabilityTheory.cond μ A {x | ∀ i, 1 ≤ i → i ≤ ℓ → x (k i) = false} ≤
        ENNReal.ofReal ((2 / Real.goldenRatio ^ 2) ^ ℓ) := by
  obtain ⟨-, hqq⟩ := basic hX hT
  set q := μ.real {x | x 2 = false}
  have hq0 : 0 ≤ q := measureReal_nonneg
  have key : ∀ (ℓ : ℕ) (k : ℕ → ℕ) (A : Set (ℕ → Bool)), 2 ≤ k 0 →
      (∀ i < ℓ, k i < k (i + 1)) →
      (∀ x y, (∀ i, 2 ≤ i → i ≤ k 0 → x i = y i) → x ∈ A → y ∈ A) →
      (∀ x ∈ A, x (k 0) = false) →
      q ^ ℓ * μ.real A ≤ μ.real (A ∩ {x | ∀ i, 1 ≤ i → i ≤ ℓ → x (k i) = false}) ∧
        μ.real (A ∩ {x | ∀ i, 1 ≤ i → i ≤ ℓ → x (k i) = false}) ≤
          (2 * q ^ 2) ^ ℓ * μ.real A := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro k A _ _ _ _
      have he : A ∩ {x : ℕ → Bool | ∀ i, 1 ≤ i → i ≤ 0 → x (k i) = false} = A :=
        Set.inter_eq_left.mpr fun x _ i h₁ h₂ => by omega
      rw [he]
      simp
    | succ ℓ ih =>
      intro k A hk0 hk hA hA0
      have h01 : k 0 < k 1 := hk 0 (by omega)
      obtain ⟨j, hj, hj1⟩ : ∃ j, k 1 = k 0 + j ∧ 1 ≤ j := ⟨k 1 - k 0, by omega, by omega⟩
      set A' := A ∩ {x | x (k 1) = false}
      have hset : A ∩ {x | ∀ i, 1 ≤ i → i ≤ ℓ + 1 → x (k i) = false} =
          A' ∩ {x | ∀ i, 1 ≤ i → i ≤ ℓ → x (k (i + 1)) = false} := by
        ext x
        simp only [A', Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hx, h⟩
          exact ⟨⟨hx, h 1 le_rfl (by omega)⟩, fun i h₁ h₂ => h (i + 1) (by omega) (by omega)⟩
        · rintro ⟨⟨hx, h₁⟩, h⟩
          refine ⟨hx, fun i hi hi' => ?_⟩
          rcases Nat.lt_or_ge i 2 with h2 | h2
          · obtain rfl : i = 1 := by omega
            exact h₁
          · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
            exact h i (by omega) (by omega)
      have hb := gap hX hT j hj1 (k 0) hk0 A hA hA0
      rw [← hj] at hb
      have hi := ih (fun i => k (i + 1)) A' (by change 2 ≤ k 1; omega)
        (fun i hi => hk (i + 1) (by omega))
        (by
          rintro x y h ⟨hx, hx'⟩
          have hle : ∀ i, i ≤ k 0 → i ≤ k 1 := fun i hi => by omega
          refine ⟨hA x y (fun i h₁ h₂ => h i h₁ (hle i h₂)) hx, ?_⟩
          change y (k 1) = false
          rw [← h (k 1) (by omega) le_rfl]
          exact hx')
        (fun x hx => hx.2)
      rw [hset]
      have hp : 0 ≤ q ^ ℓ := pow_nonneg hq0 ℓ
      have hp' : 0 ≤ (2 * q ^ 2) ^ ℓ := pow_nonneg (by positivity) ℓ
      constructor
      · calc q ^ (ℓ + 1) * μ.real A = q ^ ℓ * (q * μ.real A) := by ring
          _ ≤ q ^ ℓ * μ.real A' := mul_le_mul_of_nonneg_left hb.1 hp
          _ ≤ _ := hi.1
      · calc _ ≤ (2 * q ^ 2) ^ ℓ * μ.real A' := hi.2
          _ ≤ (2 * q ^ 2) ^ ℓ * (2 * q ^ 2 * μ.real A) := mul_le_mul_of_nonneg_left hb.2 hp'
          _ = _ := by ring
  -- The mass `q` of `{x | x 2 = false}` is `1 / φ`.
  have hqφ : q = Real.goldenRatio⁻¹ := by
    have hφ : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
      rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
      ring
    have h1 := Real.goldenRatio_sq
    have h2 := Real.goldenRatio_pos
    rw [hφ]
    nlinarith
  obtain ⟨hlo, hhi⟩ := key ℓ k A hk0 hk hA hA0
  have hm : 0 < μ.real A := ENNReal.toReal_pos hApos (measure_ne_top μ A)
  rw [ProbabilityTheory.cond_apply (measurableSet_of_dep hA), ← ofReal_measureReal,
    ← ofReal_measureReal (s := A ∩ _), ← ENNReal.ofReal_inv_of_pos hm,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le)]
  have h1 : 1 / Real.goldenRatio ^ ℓ = q ^ ℓ := by rw [hqφ, one_div, inv_pow]
  have h2 : (2 / Real.goldenRatio ^ 2) ^ ℓ = (2 * q ^ 2) ^ ℓ := by
    rw [hqφ, div_eq_mul_inv, inv_pow]
  rw [h1, h2]
  constructor
  · apply ENNReal.ofReal_le_ofReal
    rw [le_inv_mul_iff₀ hm, mul_comm]
    exact hlo
  · apply ENNReal.ofReal_le_ofReal
    rw [inv_mul_le_iff₀ hm, mul_comm]
    exact hhi

end MetaMathlibExt
