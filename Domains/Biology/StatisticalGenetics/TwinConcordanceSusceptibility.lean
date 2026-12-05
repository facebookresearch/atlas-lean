/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Genetic susceptibility from monozygotic twin concordance

A population is partitioned into `n` equally frequent genotypes, the genotype `i` having
penetrance `xᵢ` (lifetime risk) for a disease `D`. A monozygotic twin model
(`IsMonozygoticTwinModel`) is a probability space for a twin pair drawn from it: the genotype the
twins share has the population's law, each twin develops `D` with the penetrance of that genotype,
and given the genotype the two outcomes are independent. The susceptible genotypes are
`G = {i | 0 < xᵢ}`, with `m` elements, mean penetrance `x̄ = (1/m) · ∑_{i ∈ G} xᵢ` (written `x`
in the source) and penetrance variance `σ_X² = (1/m) · ∑_{i ∈ G} (xᵢ - x̄)²`; the co-twin
recurrence risk `x'` is the probability that the twin develops `D` given that its co-twin does,
and `P(D)` is the probability that the twin develops `D`.

For every such model with `m ≥ 1`, `penetranceVariance_identity_and_susceptibleFraction` derives,
from the model alone, that the probability `P(G) = m / n` that the twins' genotype is susceptible
is `P(D) / x̄`; that given a susceptible genotype and an affected co-twin, the genotype is `i ∈ G`
with probability `xᵢ / (m · x̄)`, so that `x' = x̄ + σ_X² / x̄`; that `x̄` is a root of
`x̄² - x' · x̄ + σ_X² = 0`, hence `σ_X² ≤ (x' / 2)²`; that `x̄` lies in `[x' / 2, x']` (the `+`
root) or in `(0, x' / 2]` (the `-` root), with `x̄ = x'` exactly when the susceptible penetrances
are all equal; and that `P(G) ≥ P(D) / x'`. It also shows that the boundary `x̄ = x' / 2` is
attained, by three susceptible genotypes with penetrances `t`, `t` and `(4 + 3 · √2) · t` for
`0 < t` with `(4 + 3 · √2) · t ≤ 1`, where the largest penetrance exceeds `x'`.

## References

* D. S. Goodin, P. Khankhanian, P.-A. Gourraud and N. Vince, *The nature of genetic and
  environmental susceptibility to multiple sclerosis*, PLoS ONE 16(3) (2021), e0246157,
  Methods (the relation `P(G) = P(MS) / P(MS | G)`) and the proof of Proposition #1 (the
  size-biased law, the variance identity and the quadratic in `x`),
  <https://doi.org/10.1371/journal.pone.0246157>. The paper states the two ranges as
  `x' / 2 < x̄ ≤ x'` and `0 < x̄ < x' / 2`; the closed ranges, the equivalence of `x̄ = x' / 2`
  with `σ_X² = (x' / 2)²`, the characterisation of `x̄ = x'` and the example are derived
  results.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Domains.Biology.StatisticalGenetics.TwinConcordanceSusceptibility

variable {ι : Type*} [Fintype ι]

/-- **Susceptible genotypes.** The set `G = {i | 0 < xᵢ}` of the genotypes whose penetrance `xᵢ`
for a disease `D`, the probability of developing `D` in a lifetime given the genotype, is
positive. -/
noncomputable def susceptibleGenotypes (x : ι → ℝ) : Finset ι :=
  univ.filter fun i => 0 < x i

/-- **Mean penetrance** `x̄ = (1/m) · ∑_{i ∈ G} xᵢ` of the `m` susceptible genotypes
`G = susceptibleGenotypes x`. Its value is `0` when `G` is empty. -/
noncomputable def meanPenetrance (x : ι → ℝ) : ℝ :=
  (∑ i ∈ susceptibleGenotypes x, x i) / (susceptibleGenotypes x).card

/-- **Penetrance variance** `σ_X² = (1/m) · ∑_{i ∈ G} (xᵢ - x̄)²`: the population variance of the
penetrances of the `m` susceptible genotypes `G = susceptibleGenotypes x` about their mean
`x̄ = meanPenetrance x`. Its value is `0` when `G` is empty. -/
noncomputable def penetranceVariance (x : ι → ℝ) : ℝ :=
  (∑ i ∈ susceptibleGenotypes x, (x i - meanPenetrance x) ^ 2) / (susceptibleGenotypes x).card

/-- **Susceptible fraction** `P(G) = m / n`: the number `m` of susceptible genotypes
`G = susceptibleGenotypes x` over the number `n` of genotypes. Its value is `0` when there are no
genotypes. -/
noncomputable def susceptibleFraction (x : ι → ℝ) : ℝ :=
  (susceptibleGenotypes x).card / Fintype.card ι

/-- **Monozygotic twin model.** The measure `μ` on `Ω` models a monozygotic twin pair drawn from
a population of finitely many genotypes `ι`, the genotype `i` having penetrance `xᵢ` for a
disease `D`: `g ω` is the genotype the two twins share, `A` is the event that the twin develops
`D` and `B` is the event that its co-twin does. The model asks that

* `μ` is a probability measure and the events `{g = i}`, `A` and `B` are measurable;
* the `n` genotypes are equally frequent, `μ(g = i) = 1 / n` for every `i`: monozygotic twinning
  being non-hereditary, a twin pair carries the population's genotype frequencies;
* each twin develops `D` with the penetrance of its genotype,
  `μ(A | g = i) = μ(B | g = i) = xᵢ` for every `i`;
* given the genotype, the outcomes of the two twins are independent: `A` and `B` are independent
  under the conditional probability `μ(· | g = i)` for every `i`. -/
structure IsMonozygoticTwinModel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (g : Ω → ι)
    (A B : Set Ω) (x : ι → ℝ) : Prop where
  /-- The measure is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- Each event `{g = i}` is measurable. -/
  measurableSet_genotype (i : ι) : MeasurableSet (g ⁻¹' {i})
  /-- The event that the twin develops the disease is measurable. -/
  measurableSet_twin : MeasurableSet A
  /-- The event that the co-twin develops the disease is measurable. -/
  measurableSet_coTwin : MeasurableSet B
  /-- The `n` genotypes are equally frequent: `μ(g = i) = 1 / n`. -/
  genotype_equally_frequent (i : ι) : μ.real (g ⁻¹' {i}) = (Fintype.card ι : ℝ)⁻¹
  /-- The twin develops the disease with the penetrance of its genotype: `μ(A | g = i) = xᵢ`. -/
  penetrance_twin (i : ι) : (μ[|g ⁻¹' {i}]).real A = x i
  /-- The co-twin develops the disease with the penetrance of its genotype:
  `μ(B | g = i) = xᵢ`. -/
  penetrance_coTwin (i : ι) : (μ[|g ⁻¹' {i}]).real B = x i
  /-- Given the genotype, the outcomes of the two twins are independent. -/
  indepSet_cond (i : ι) : IndepSet A B μ[|g ⁻¹' {i}]

/-- **Co-twin recurrence risk** `x' = μ(A | B)`, the conditional probability of `A` given `B`
under `μ`; its value is `0` when `μ(B)` is `0` or `∞`. In a monozygotic twin model
(`IsMonozygoticTwinModel`), it is the probability that the twin develops the disease (`A`) given
that its co-twin does (`B`). -/
noncomputable def coTwinRecurrenceRisk {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : Set Ω) : ℝ :=
  (μ[|B]).real A

/-! ### Computations in a monozygotic twin model -/

private lemma susceptible_setOf_eq {Ω : Type*} (x : ι → ℝ) (g : Ω → ι) :
    {ω | 0 < x (g ω)} = g ⁻¹' (susceptibleGenotypes x : Set ι) := by
  ext ω
  simp [susceptibleGenotypes]

section Model

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → ι} {A B : Set Ω}
  {x : ι → ℝ}

private lemma real_cond_apply {s : Set Ω} (hs : MeasurableSet s) (t : Set Ω) :
    (μ[|s]).real t = (μ.real s)⁻¹ * μ.real (s ∩ t) := by
  simp only [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv]

private lemma penetrance_eq_zero_of_notMem (h : IsMonozygoticTwinModel μ g A B x) {i : ι}
    (hi : i ∉ susceptibleGenotypes x) : x i = 0 := by
  have h0 : 0 ≤ x i := h.penetrance_twin i ▸ measureReal_nonneg
  have h1 : ¬ 0 < x i := by simpa [susceptibleGenotypes] using hi
  linarith [not_lt.mp h1]

private lemma measurableSet_preimage (h : IsMonozygoticTwinModel μ g A B x) (s : Set ι) :
    MeasurableSet (g ⁻¹' s) := by
  rw [← Set.biUnion_preimage_singleton]
  exact MeasurableSet.biUnion s.to_countable fun i _ => h.measurableSet_genotype i

-- The mass of `{g = i} ∩ E` when `E` has conditional probability `c` given `g = i`.
private lemma real_genotype_inter (h : IsMonozygoticTwinModel μ g A B x) (i : ι) {E : Set Ω}
    {c : ℝ} (hE : (μ[|g ⁻¹' {i}]).real E = c) :
    μ.real (g ⁻¹' {i} ∩ E) = c / Fintype.card ι := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    positivity
  rw [real_cond_apply (h.measurableSet_genotype i), h.genotype_equally_frequent, inv_inv] at hE
  rw [eq_div_iff hn, ← hE, mul_comm]

private lemma real_genotype_inter_twin (h : IsMonozygoticTwinModel μ g A B x) (i : ι) :
    μ.real (g ⁻¹' {i} ∩ A) = x i / Fintype.card ι :=
  real_genotype_inter h i (h.penetrance_twin i)

private lemma real_genotype_inter_coTwin (h : IsMonozygoticTwinModel μ g A B x) (i : ι) :
    μ.real (g ⁻¹' {i} ∩ B) = x i / Fintype.card ι :=
  real_genotype_inter h i (h.penetrance_coTwin i)

private lemma real_genotype_inter_both (h : IsMonozygoticTwinModel μ g A B x) (i : ι) :
    μ.real (g ⁻¹' {i} ∩ (B ∩ A)) = x i ^ 2 / Fintype.card ι := by
  refine real_genotype_inter h i ?_
  rw [Set.inter_comm, measureReal_def, (h.indepSet_cond i).measure_inter_eq_mul,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, h.penetrance_twin,
    h.penetrance_coTwin, sq]

-- The mass of `{g ∈ s} ∩ E`, split over the genotypes of `s`.
private lemma real_preimage_inter (h : IsMonozygoticTwinModel μ g A B x) (s : Finset ι)
    {E : Set Ω} (hE : MeasurableSet E) :
    μ.real (g ⁻¹' (s : Set ι) ∩ E) = ∑ i ∈ s, μ.real (g ⁻¹' {i} ∩ E) := by
  have := h.isProbabilityMeasure
  have hU : g ⁻¹' (s : Set ι) ∩ E = ⋃ i ∈ s, (g ⁻¹' {i} ∩ E) := by
    ext ω
    simp
  rw [hU, measureReal_biUnion_finset]
  · intro i _ j _ hij
    exact ((Set.disjoint_singleton.mpr hij).preimage g).mono Set.inter_subset_left
      Set.inter_subset_left
  · exact fun i _ => (h.measurableSet_genotype i).inter hE

-- The mass of `E` over all genotypes.
private lemma real_eq_sum (h : IsMonozygoticTwinModel μ g A B x) {E : Set Ω}
    (hE : MeasurableSet E) : μ.real E = ∑ i, μ.real (g ⁻¹' {i} ∩ E) := by
  simpa using real_preimage_inter h univ hE

-- Off the susceptible genotypes the penetrance vanishes, so sums may run over all genotypes.
private lemma sum_susceptible_eq (h : IsMonozygoticTwinModel μ g A B x) {f : ℝ → ℝ}
    (hf : f 0 = 0) : ∑ i ∈ susceptibleGenotypes x, f (x i) = ∑ i, f (x i) := by
  refine sum_subset (subset_univ _) fun i _ hi => ?_
  rw [penetrance_eq_zero_of_notMem h hi, hf]

end Model

/-! ### The algebra of the variance identity -/

omit [Fintype ι] in
-- The sum of squared deviations from `a`.
private lemma sum_sub_sq (s : Finset ι) (x : ι → ℝ) (a : ℝ) :
    ∑ i ∈ s, (x i - a) ^ 2 = ∑ i ∈ s, x i ^ 2 - 2 * a * ∑ i ∈ s, x i + s.card * a ^ 2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sum]
  congr 1
  congr 1
  exact sum_congr rfl fun i _ => by ring

-- For a positive mean `x` and a nonnegative `σ²` with `x' = x + σ² / x`: the quadratic, its
-- roots, the bound on `σ²`, the two ranges and the meeting point of the two branches.
private lemma quadratic_facts {x σ2 x' : ℝ} (hx : 0 < x) (hσ : 0 ≤ σ2)
    (hx' : x' = x + σ2 / x) :
    σ2 = x * (x' - x) ∧ x ^ 2 - x' * x + σ2 = 0 ∧
    (x = (x' + √(x' ^ 2 - 4 * σ2)) / 2 ∨ x = (x' - √(x' ^ 2 - 4 * σ2)) / 2) ∧
    σ2 ≤ (x' / 2) ^ 2 ∧
    ((x' / 2 ≤ x ∧ x ≤ x' ∧ x = (x' + √(x' ^ 2 - 4 * σ2)) / 2) ∨
      (0 < x ∧ x ≤ x' / 2 ∧ x = (x' - √(x' ^ 2 - 4 * σ2)) / 2)) ∧
    (x = x' / 2 ↔ σ2 = (x' / 2) ^ 2) ∧ x ≤ x' := by
  have hσx : σ2 = x * (x' - x) := by
    rw [hx']
    field_simp
    ring
  have hdisc : x' ^ 2 - 4 * σ2 = (x' - 2 * x) ^ 2 := by
    rw [hσx]
    ring
  have hroot : √(x' ^ 2 - 4 * σ2) = |x' - 2 * x| := by
    rw [hdisc, Real.sqrt_sq_eq_abs]
  have hle : x ≤ x' := by
    have : 0 ≤ σ2 / x := div_nonneg hσ hx.le
    linarith
  have hupper : x' / 2 ≤ x → x = (x' + √(x' ^ 2 - 4 * σ2)) / 2 := fun hx2 => by
    rw [hroot, abs_of_nonpos (by linarith)]
    ring
  have hlower : x ≤ x' / 2 → x = (x' - √(x' ^ 2 - 4 * σ2)) / 2 := fun hx2 => by
    rw [hroot, abs_of_nonneg (by linarith)]
    ring
  refine ⟨hσx, by rw [hσx]; ring, ?_, ?_, ?_, ?_, hle⟩
  · rcases le_total (x' / 2) x with hx2 | hx2
    · exact Or.inl (hupper hx2)
    · exact Or.inr (hlower hx2)
  · nlinarith [sq_nonneg (x' - 2 * x)]
  · rcases le_total (x' / 2) x with hx2 | hx2
    · exact Or.inl ⟨hx2, hle, hupper hx2⟩
    · exact Or.inr ⟨hx, hx2, hlower hx2⟩
  · constructor
    · intro hx2
      rw [hσx, hx2]
      ring
    · intro hσ2
      have h0 : (x' - 2 * x) ^ 2 = 0 := by
        rw [← hdisc, hσ2]
        ring
      have : x' - 2 * x = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp h0
      linarith

/-! ### The model's probabilities in terms of the penetrances -/

section Facts

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → ι} {A B : Set Ω}
  {x : ι → ℝ}

-- The co-twin recurrence risk is `(∑_{i ∈ G} xᵢ²) / ∑_{i ∈ G} xᵢ`.
private lemma coTwinRecurrenceRisk_eq (h : IsMonozygoticTwinModel μ g A B x) :
    coTwinRecurrenceRisk μ A B =
      (∑ i ∈ susceptibleGenotypes x, x i ^ 2) / ∑ i ∈ susceptibleGenotypes x, x i := by
  have hB := real_eq_sum h h.measurableSet_coTwin
  have hBA := real_eq_sum h (h.measurableSet_coTwin.inter h.measurableSet_twin)
  simp only [real_genotype_inter_coTwin h, real_genotype_inter_both h, ← sum_div] at hB hBA
  rw [coTwinRecurrenceRisk, real_cond_apply h.measurableSet_coTwin, hB, hBA,
    sum_susceptible_eq h (f := fun y => y ^ 2) (by norm_num),
    sum_susceptible_eq h (f := fun y => y) rfl]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [univ_eq_empty]
  · have hn : (Fintype.card ι : ℝ) ≠ 0 := by
      have : 0 < Fintype.card ι := Fintype.card_pos
      positivity
    field_simp

end Facts

/-! ### A model with given penetrances -/

section Construction

-- The probability `p` of `true` and `1 - p` of `false`.
private noncomputable def bern (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

-- Genotype uniform, then two outcomes independent given the genotype, each with its penetrance.
private noncomputable def twinWeight (x : ι → ℝ) (ω : ι × Bool × Bool) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * (bern (x ω.1) ω.2.1 * bern (x ω.1) ω.2.2)

private lemma twinWeight_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (ω : ι × Bool × Bool) : 0 ≤ twinWeight x ω := by
  have hb : ∀ b, 0 ≤ bern (x ω.1) b := fun b => by
    cases b <;> simp [bern, (hx ω.1).1, (hx ω.1).2]
  unfold twinWeight
  have := hb ω.2.1
  have := hb ω.2.2
  positivity

private lemma sum_bern (p : ℝ) : ∑ b, bern p b = 1 := by
  simp [bern]

private lemma sum_twinWeight [Nonempty ι] (x : ι → ℝ) : ∑ ω, twinWeight x ω = 1 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by
    have : 0 < Fintype.card ι := Fintype.card_pos
    positivity
  simp only [twinWeight, Fintype.sum_prod_type, ← mul_sum, sum_bern, mul_one, sum_const,
    card_univ, nsmul_eq_mul]
  field_simp

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

private noncomputable def twinPMF [Nonempty ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    PMF (ι × Bool × Bool) :=
  PMF.ofFintype (fun ω => ENNReal.ofReal (twinWeight x ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => twinWeight_nonneg hx ω, sum_twinWeight,
      ENNReal.ofReal_one])

private lemma twinPMF_real [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (s : Set (ι × Bool × Bool)) :
    (twinPMF x hx).toMeasure.real s = ∑ ω, s.indicator (twinWeight x) ω := by
  classical
  rw [measureReal_def, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum]
  · refine sum_congr rfl fun ω _ => ?_
    by_cases hω : ω ∈ s
    · simp [Set.indicator_of_mem hω, twinPMF, PMF.ofFintype_apply,
        ENNReal.toReal_ofReal (twinWeight_nonneg hx ω)]
    · simp [Set.indicator_of_notMem hω]
  · intro ω _
    by_cases hω : ω ∈ s
    · simp [Set.indicator_of_mem hω, twinPMF, PMF.ofFintype_apply]
    · simp [Set.indicator_of_notMem hω]

private lemma twinPMF_real_genotype_inter [Nonempty ι] {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (i : ι) (E : Set (Bool × Bool)) :
    (twinPMF x hx).toMeasure.real (Prod.fst ⁻¹' {i} ∩ Prod.snd ⁻¹' E) =
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ ab, E.indicator (fun ab => bern (x i) ab.1 * bern (x i) ab.2) ab := by
  classical
  rw [twinPMF_real, Fintype.sum_prod_type, sum_eq_single i]
  · rw [mul_sum]
    refine sum_congr rfl fun ab _ => ?_
    by_cases hab : ab ∈ E
    · rw [Set.indicator_of_mem (by simp [hab]), Set.indicator_of_mem hab]
      rfl
    · rw [Set.indicator_of_notMem (by simp [hab]), Set.indicator_of_notMem hab, mul_zero]
  · intro j _ hj
    exact sum_eq_zero fun ab _ => Set.indicator_of_notMem (by simp [hj]) _
  · simp

private lemma isMonozygoticTwinModel_twinPMF [Nonempty ι] (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    IsMonozygoticTwinModel (twinPMF x hx).toMeasure Prod.fst {ω | ω.2.1} {ω | ω.2.2} x := by
  classical
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by
    have : 0 < Fintype.card ι := Fintype.card_pos
    positivity
  have hmeas : ∀ s : Set (ι × Bool × Bool), MeasurableSet s := fun s => s.toFinite.measurableSet
  have hmass : ∀ (i : ι) (E : Set (Bool × Bool)),
      (twinPMF x hx).toMeasure.real (Prod.fst ⁻¹' {i} ∩ Prod.snd ⁻¹' E) =
        (Fintype.card ι : ℝ)⁻¹ *
          ∑ ab, E.indicator (fun ab => bern (x i) ab.1 * bern (x i) ab.2) ab :=
    twinPMF_real_genotype_inter hx
  have hG : ∀ i, (twinPMF x hx).toMeasure.real (Prod.fst ⁻¹' {i}) = (Fintype.card ι : ℝ)⁻¹ := by
    intro i
    have := hmass i Set.univ
    rw [Set.preimage_univ, Set.inter_univ, Set.indicator_univ] at this
    rw [this, Fintype.sum_prod_type]
    simp only [bern, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    ring
  have hGA : ∀ i, (twinPMF x hx).toMeasure.real (Prod.fst ⁻¹' {i} ∩ {ω | ω.2.1}) =
      (Fintype.card ι : ℝ)⁻¹ * x i := by
    intro i
    refine (hmass i {ab | ab.1}).trans ?_
    rw [Fintype.sum_prod_type]
    simp [Set.indicator_apply, bern]
    ring
  have hGB : ∀ i, (twinPMF x hx).toMeasure.real (Prod.fst ⁻¹' {i} ∩ {ω | ω.2.2}) =
      (Fintype.card ι : ℝ)⁻¹ * x i := by
    intro i
    refine (hmass i {ab | ab.2}).trans ?_
    rw [Fintype.sum_prod_type]
    simp [Set.indicator_apply, bern]
    ring
  have hGAB : ∀ i, (twinPMF x hx).toMeasure.real (Prod.fst ⁻¹' {i} ∩ ({ω | ω.2.1} ∩ {ω | ω.2.2})) =
      (Fintype.card ι : ℝ)⁻¹ * (x i * x i) := by
    intro i
    refine (hmass i {ab | ab.1 ∧ ab.2}).trans ?_
    rw [Fintype.sum_prod_type]
    simp [Set.indicator_apply, bern]
  refine ⟨inferInstance, fun i => hmeas _, hmeas _, hmeas _, hG, fun i => ?_, fun i => ?_,
    fun i => ?_⟩
  · rw [real_cond_apply (hmeas _), hG, hGA]
    field_simp
  · rw [real_cond_apply (hmeas _), hG, hGB]
    field_simp
  · rw [indepSet_iff_measure_inter_eq_mul (hmeas _) (hmeas _) _,
      ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def,
      real_cond_apply (hmeas _), real_cond_apply (hmeas _), real_cond_apply (hmeas _), hG, hGA,
      hGB, hGAB]
    field_simp

end Construction

-- The boundary example: penetrances `t`, `t` and `(4 + 3 · √2) · t`.
private lemma boundary_example {t : ℝ} (ht : 0 < t) (htle : (4 + 3 * √2) * t ≤ 1) :
    let p : Fin 3 → ℝ := ![t, t, (4 + 3 * √2) * t]
    ∃ ν : Measure (Fin 3 × Bool × Bool),
      IsMonozygoticTwinModel ν Prod.fst {ω | ω.2.1} {ω | ω.2.2} p ∧
      (susceptibleGenotypes p).card = 3 ∧ meanPenetrance p = (2 + √2) * t ∧
      coTwinRecurrenceRisk ν {ω | ω.2.1} {ω | ω.2.2} = (4 + 2 * √2) * t ∧
      meanPenetrance p = coTwinRecurrenceRisk ν {ω | ω.2.1} {ω | ω.2.2} / 2 ∧
      coTwinRecurrenceRisk ν {ω | ω.2.1} {ω | ω.2.2} < p 2 := by
  intro p
  have h2 : (0 : ℝ) < √2 := by positivity
  have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : 0 < (4 + 3 * √2) * t := by positivity
  have hcle : t ≤ (4 + 3 * √2) * t := by nlinarith [mul_pos h2 ht]
  have hpos : ∀ i, 0 < p i := by
    intro i
    fin_cases i
    · exact ht
    · exact ht
    · exact hc
  have hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := by
    intro i
    refine ⟨(hpos i).le, ?_⟩
    fin_cases i
    · exact hcle.trans htle
    · exact hcle.trans htle
    · exact htle
  have hsusc : susceptibleGenotypes p = univ := filter_true_of_mem fun i _ => hpos i
  have hmodel := isMonozygoticTwinModel_twinPMF p hp
  have hx' := coTwinRecurrenceRisk_eq hmodel
  rw [hsusc, Fin.sum_univ_three, Fin.sum_univ_three] at hx'
  have hmean : meanPenetrance p = (2 + √2) * t := by
    rw [meanPenetrance, hsusc, Fin.sum_univ_three, card_univ, Fintype.card_fin]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast
    ring
  have hrisk : coTwinRecurrenceRisk (twinPMF p hp).toMeasure {ω | ω.2.1} {ω | ω.2.2} =
      (4 + 2 * √2) * t := by
    rw [hx']
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [div_eq_iff (by positivity)]
    linear_combination 3 * t ^ 2 * h22
  refine ⟨_, hmodel, by simp [hsusc], hmean, hrisk, by rw [hmean, hrisk]; ring, ?_⟩
  rw [hrisk]
  simp only [p, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  nlinarith [mul_pos h2 ht]

-- The clauses about a monozygotic twin model.
private lemma model_facts {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → ι}
    {A B : Set Ω} {x : ι → ℝ} (h : IsMonozygoticTwinModel μ g A B x)
    (hG : (susceptibleGenotypes x).Nonempty) :
    let G := {ω | 0 < x (g ω)}
    let m : ℝ := (susceptibleGenotypes x).card
    let xbar := meanPenetrance x
    let σ2 := penetranceVariance x
    let x' := coTwinRecurrenceRisk μ A B
    (μ.real G = susceptibleFraction x ∧ μ.real A = (∑ i, x i) / Fintype.card ι ∧
      (μ[|G]).real A = xbar ∧ μ (A \ G) = 0 ∧ μ (B \ G) = 0 ∧ x' = (μ[|G ∩ B]).real A) ∧
    susceptibleFraction x = μ.real A / xbar ∧
    (∀ i ∈ susceptibleGenotypes x, (μ[|G ∩ B]).real (g ⁻¹' {i}) = x i / (m * xbar)) ∧
    x' = (∑ i ∈ susceptibleGenotypes x, x i ^ 2) / m / xbar ∧ x' = xbar + σ2 / xbar ∧
    σ2 = xbar * (x' - xbar) ∧
    xbar ^ 2 - x' * xbar + σ2 = 0 ∧
    (xbar = (x' + √(x' ^ 2 - 4 * σ2)) / 2 ∨ xbar = (x' - √(x' ^ 2 - 4 * σ2)) / 2) ∧
    σ2 ≤ (x' / 2) ^ 2 ∧
    ((x' / 2 ≤ xbar ∧ xbar ≤ x' ∧ xbar = (x' + √(x' ^ 2 - 4 * σ2)) / 2) ∨
      (0 < xbar ∧ xbar ≤ x' / 2 ∧ xbar = (x' - √(x' ^ 2 - 4 * σ2)) / 2)) ∧
    (xbar = x' ↔ ∀ i ∈ susceptibleGenotypes x, ∀ j ∈ susceptibleGenotypes x, x i = x j) ∧
    (xbar = x' / 2 ↔ σ2 = (x' / 2) ^ 2) ∧
    xbar ≤ x' ∧ μ.real A / x' ≤ susceptibleFraction x := by
  intro G m xbar σ2 x'
  classical
  have := h.isProbabilityMeasure
  set s := susceptibleGenotypes x with hs_def
  have hGeq : G = g ⁻¹' (s : Set ι) := susceptible_setOf_eq x g
  have hGm : MeasurableSet G := hGeq ▸ measurableSet_preimage h _
  obtain ⟨i₀, hi₀⟩ := hG
  have hn : (0 : ℝ) < Fintype.card ι := by
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
    exact_mod_cast this
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := hn.ne'
  have hm : (0 : ℝ) < m := by
    have : 0 < s.card := card_pos.mpr ⟨i₀, hi₀⟩
    change (0 : ℝ) < (s.card : ℝ)
    exact_mod_cast this
  have hm0 : m ≠ 0 := hm.ne'
  have hpos : ∀ i ∈ s, 0 < x i := fun i hi => (mem_filter.mp hi).2
  have hS : 0 < ∑ i ∈ s, x i := sum_pos hpos ⟨i₀, hi₀⟩
  have hS0 : ∑ i ∈ s, x i ≠ 0 := hS.ne'
  have hSall : ∑ i, x i = ∑ i ∈ s, x i := (sum_susceptible_eq h (f := fun y => y) rfl).symm
  have hxbar : xbar = (∑ i ∈ s, x i) / m := rfl
  have hxpos : 0 < xbar := div_pos hS hm
  have hx0 : xbar ≠ 0 := hxpos.ne'
  have hmx : m * xbar = ∑ i ∈ s, x i := by
    rw [hxbar]
    field_simp
  -- The masses of the events involved.
  have hμA : μ.real A = (∑ i, x i) / Fintype.card ι := by
    rw [real_eq_sum h h.measurableSet_twin, sum_div]
    exact sum_congr rfl fun i _ => real_genotype_inter_twin h i
  have hμG : μ.real G = m / Fintype.card ι := by
    rw [hGeq, ← sum_measureReal_preimage_singleton s fun i _ => h.measurableSet_genotype i]
    simp only [h.genotype_equally_frequent, sum_const, nsmul_eq_mul]
    rfl
  have hμGA : μ.real (G ∩ A) = (∑ i ∈ s, x i) / Fintype.card ι := by
    rw [hGeq, real_preimage_inter h s h.measurableSet_twin, sum_div]
    exact sum_congr rfl fun i _ => real_genotype_inter_twin h i
  have hμGB : μ.real (G ∩ B) = (∑ i ∈ s, x i) / Fintype.card ι := by
    rw [hGeq, real_preimage_inter h s h.measurableSet_coTwin, sum_div]
    exact sum_congr rfl fun i _ => real_genotype_inter_coTwin h i
  have hμGBA : μ.real (G ∩ B ∩ A) = (∑ i ∈ s, x i ^ 2) / Fintype.card ι := by
    rw [Set.inter_assoc, hGeq,
      real_preimage_inter h s (h.measurableSet_coTwin.inter h.measurableSet_twin), sum_div]
    exact sum_congr rfl fun i _ => real_genotype_inter_both h i
  -- The co-twin recurrence risk and the penetrance variance.
  have hx'eq : x' = (∑ i ∈ s, x i ^ 2) / ∑ i ∈ s, x i := coTwinRecurrenceRisk_eq h
  have hx'G : (μ[|G ∩ B]).real A = (∑ i ∈ s, x i ^ 2) / ∑ i ∈ s, x i := by
    rw [real_cond_apply (hGm.inter h.measurableSet_coTwin), hμGB, hμGBA]
    field_simp
  have hσdef : σ2 = (∑ i ∈ s, (x i - xbar) ^ 2) / m := rfl
  have hσ : σ2 = (∑ i ∈ s, x i ^ 2) / m - xbar ^ 2 := by
    rw [hσdef, sum_sub_sq, ← hmx]
    field_simp
    ring
  have hσnn : 0 ≤ σ2 := by
    rw [hσdef]
    exact div_nonneg (sum_nonneg fun i _ => sq_nonneg _) hm.le
  have hx'σ : x' = xbar + σ2 / xbar := by
    rw [hx'eq, hσ, ← hmx]
    field_simp
    ring
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := quadratic_facts hxpos hσnn hx'σ
  have hfrac : susceptibleFraction x = μ.real A / xbar := by
    rw [hμA, hSall, ← hmx]
    change m / Fintype.card ι = _
    field_simp
  -- `A` and `B` lie in `G` up to null sets: the penetrance vanishes off `G`.
  have hnull : ∀ E : Set Ω, MeasurableSet E → (∀ i, μ.real (g ⁻¹' {i} ∩ E) = x i / Fintype.card ι) →
      μ (E \ G) = 0 := by
    intro E hE hEi
    have hset : E \ G = g ⁻¹' ((sᶜ : Finset ι) : Set ι) ∩ E := by
      ext ω
      simp [hGeq, and_comm]
    rw [← measureReal_eq_zero_iff, hset, real_preimage_inter h sᶜ hE]
    refine sum_eq_zero fun i hi => ?_
    rw [hEi, penetrance_eq_zero_of_notMem h (mem_compl.mp hi), zero_div]
  refine ⟨⟨?_, hμA, ?_, hnull A h.measurableSet_twin (real_genotype_inter_twin h),
    hnull B h.measurableSet_coTwin (real_genotype_inter_coTwin h), ?_⟩, hfrac, ?_, ?_, hx'σ, h1,
    h2, h3, h4, h5, ?_, h6, h7, ?_⟩
  · rw [hμG]
    rfl
  · rw [real_cond_apply hGm, hμG, hμGA, hxbar]
    field_simp
  · rw [hx'eq, hx'G]
  · intro i hi
    rw [real_cond_apply (hGm.inter h.measurableSet_coTwin), hμGB]
    have hset : G ∩ B ∩ g ⁻¹' {i} = g ⁻¹' {i} ∩ B := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hGeq, mem_coe]
      constructor
      · rintro ⟨⟨_, hB⟩, rfl⟩
        exact ⟨rfl, hB⟩
      · rintro ⟨rfl, hB⟩
        exact ⟨⟨hi, hB⟩, rfl⟩
    rw [hset, real_genotype_inter_coTwin h i, hmx]
    field_simp
  · rw [hx'eq, ← hmx]
    field_simp
  · have hσ0 : σ2 = 0 ↔ ∀ i ∈ s, x i = xbar := by
      rw [hσdef, div_eq_zero_iff, or_iff_left hm0,
        sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _]
      simp only [sq_eq_zero_iff, sub_eq_zero]
    have hxx : xbar = x' ↔ σ2 = 0 := by
      rw [h1]
      constructor
      · intro he
        rw [← he]
        ring
      · intro h0
        rcases mul_eq_zero.mp h0 with h0 | h0
        · exact absurd h0 hx0
        · linarith
    rw [hxx, hσ0]
    constructor
    · intro hall i hi j hj
      rw [hall i hi, hall j hj]
    · intro hall i hi
      have hconst : ∀ j ∈ s, x j = x i := fun j hj => hall j hj i hi
      have hsum : ∑ j ∈ s, x j = m * x i := by
        rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
      rw [hxbar, hsum]
      field_simp
  · rw [hfrac]
    exact div_le_div_of_nonneg_left measureReal_nonneg hxpos h7

/-- **Penetrance variance identity and the susceptible fraction** (Goodin, Khankhanian, Gourraud
and Vince 2021). The statement has two parts.

First, let `μ` be a monozygotic twin model (`IsMonozygoticTwinModel μ g A B x`): `g` is the
genotype the twins share, among `n` equally frequent genotypes `ι`, the genotype `i` having
penetrance `xᵢ` for a disease `D`, and `A`, `B` are the events that the twin, respectively its
co-twin, develops `D`. Let the susceptible genotypes `G = susceptibleGenotypes x = {i | 0 < xᵢ}`
be nonempty, with `m` elements, and write `G` also for the event `{ω | 0 < x (g ω)}` that the
twins' genotype is susceptible. Write `x̄ = meanPenetrance x = (1/m) · ∑_{i ∈ G} xᵢ` for the mean
penetrance (`x` in the source), `σ_X² = penetranceVariance x = (1/m) · ∑_{i ∈ G} (xᵢ - x̄)²`,
`P(G) = susceptibleFraction x = m / n` and `x' = coTwinRecurrenceRisk μ A B = μ(A | B)`. Then:

* `μ(G) = P(G)`, the twin's risk `P(D) = μ(A)` is `(1/n) · ∑_{i ∈ ι} xᵢ`, `μ(A | G) = x̄`,
  `μ(A \ G) = 0`, `μ(B \ G) = 0` and `x' = μ(A | G ∩ B)`;
* the susceptible fraction is `P(G) = μ(A) / x̄`;
* for every `i ∈ G`, `μ(g = i | G ∩ B) = xᵢ / (m · x̄)`, and
  `x' = ((1/m) · ∑_{i ∈ G} xᵢ²) / x̄ = x̄ + σ_X² / x̄`, equivalently `σ_X² = x̄ · (x' - x̄)`;
* `x̄² - x' · x̄ + σ_X² = 0`; `x̄ = (x' + √(x'² - 4 · σ_X²)) / 2` or
  `x̄ = (x' - √(x'² - 4 · σ_X²)) / 2`; and `σ_X² ≤ (x' / 2)²`;
* either `x' / 2 ≤ x̄ ≤ x'` and `x̄ = (x' + √(x'² - 4 · σ_X²)) / 2`, or `0 < x̄ ≤ x' / 2` and
  `x̄ = (x' - √(x'² - 4 · σ_X²)) / 2`; `x̄ = x'` if and only if `xᵢ = xⱼ` for all `i, j ∈ G`;
  and `x̄ = x' / 2` if and only if `σ_X² = (x' / 2)²`;
* `x̄ ≤ x'` and `μ(A) / x' ≤ P(G)`.

Second, for every `t > 0` with `(4 + 3 · √2) · t ≤ 1`, the three penetrances
`p = (t, t, (4 + 3 · √2) · t)` have a monozygotic twin model `ν` on `Fin 3 × Bool × Bool` (the
genotype is the first coordinate; the twin, respectively the co-twin, develops `D` when the
second, respectively the third, coordinate is `true`) in which the boundary `x̄ = x' / 2` is
attained: all three genotypes are susceptible, `x̄ = (2 + √2) · t`, `x' = (4 + 2 · √2) · t`,
`x̄ = x' / 2`, and the third penetrance `(4 + 3 · √2) · t` exceeds `x'`.

The paper states the ranges as `x' / 2 < x̄ ≤ x'` and `0 < x̄ < x' / 2`; the closed ranges, the
equivalence of `x̄ = x' / 2` with `σ_X² = (x' / 2)²`, the characterisation of `x̄ = x'` and the
example are derived results.

Source: D. S. Goodin, P. Khankhanian, P.-A. Gourraud, N. Vince, PLoS ONE 16(3) (2021) e0246157,
Methods and the proof of Proposition #1. -/
theorem penetranceVariance_identity_and_susceptibleFraction :
    (∀ {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → ι}
      {A B : Set Ω} {x : ι → ℝ}, IsMonozygoticTwinModel μ g A B x →
      (susceptibleGenotypes x).Nonempty →
      let G := {ω | 0 < x (g ω)}
      let m : ℝ := (susceptibleGenotypes x).card
      let xbar := meanPenetrance x
      let σ2 := penetranceVariance x
      let x' := coTwinRecurrenceRisk μ A B
      (μ.real G = susceptibleFraction x ∧ μ.real A = (∑ i, x i) / Fintype.card ι ∧
        (μ[|G]).real A = xbar ∧ μ (A \ G) = 0 ∧ μ (B \ G) = 0 ∧ x' = (μ[|G ∩ B]).real A) ∧
      susceptibleFraction x = μ.real A / xbar ∧
      (∀ i ∈ susceptibleGenotypes x, (μ[|G ∩ B]).real (g ⁻¹' {i}) = x i / (m * xbar)) ∧
      x' = (∑ i ∈ susceptibleGenotypes x, x i ^ 2) / m / xbar ∧ x' = xbar + σ2 / xbar ∧
      σ2 = xbar * (x' - xbar) ∧
      xbar ^ 2 - x' * xbar + σ2 = 0 ∧
      (xbar = (x' + √(x' ^ 2 - 4 * σ2)) / 2 ∨ xbar = (x' - √(x' ^ 2 - 4 * σ2)) / 2) ∧
      σ2 ≤ (x' / 2) ^ 2 ∧
      ((x' / 2 ≤ xbar ∧ xbar ≤ x' ∧ xbar = (x' + √(x' ^ 2 - 4 * σ2)) / 2) ∨
        (0 < xbar ∧ xbar ≤ x' / 2 ∧ xbar = (x' - √(x' ^ 2 - 4 * σ2)) / 2)) ∧
      (xbar = x' ↔ ∀ i ∈ susceptibleGenotypes x, ∀ j ∈ susceptibleGenotypes x, x i = x j) ∧
      (xbar = x' / 2 ↔ σ2 = (x' / 2) ^ 2) ∧
      xbar ≤ x' ∧ μ.real A / x' ≤ susceptibleFraction x) ∧
    ∀ t : ℝ, 0 < t → (4 + 3 * √2) * t ≤ 1 →
      let p : Fin 3 → ℝ := ![t, t, (4 + 3 * √2) * t]
      ∃ ν : Measure (Fin 3 × Bool × Bool),
        IsMonozygoticTwinModel ν Prod.fst {ω | ω.2.1} {ω | ω.2.2} p ∧
        (susceptibleGenotypes p).card = 3 ∧ meanPenetrance p = (2 + √2) * t ∧
        coTwinRecurrenceRisk ν {ω | ω.2.1} {ω | ω.2.2} = (4 + 2 * √2) * t ∧
        meanPenetrance p = coTwinRecurrenceRisk ν {ω | ω.2.1} {ω | ω.2.2} / 2 ∧
        coTwinRecurrenceRisk ν {ω | ω.2.1} {ω | ω.2.2} < p 2 :=
  ⟨fun h hG => model_facts h hG, fun _ ht htle => boundary_example ht htle⟩

end Domains.Biology.StatisticalGenetics.TwinConcordanceSusceptibility
