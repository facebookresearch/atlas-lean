/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import Mathlib.Probability.ConditionalProbability

/-!
# Wasserstein cost of mixtures with common weights

Let `ι` be a finite type and `w : ι → ℝ≥0` weights with `∑ i, w i = 1`. For probability measures
`ν i` on a measurable space `X`, the mixture `∑ i, w i • ν i` is a probability measure
(`mixture`). Let `X` be a (pseudo-)extended metric space with a σ-algebra and `p > 0`. Mixing two
families of probability measures on `X` with the same weights costs at most the weighted average of
the `p`-th power Wasserstein costs:
`W_p(∑ i, w i ν i, ∑ i, w i μ i) ^ p ≤ ∑ i, w i W_p(ν i, μ i) ^ p` in `[0, ∞]`, where `0 · ∞ = 0`.
If measurable events `A i` of positive probability partition a probability space `(Ω, P)`, the law
of an almost everywhere measurable `U : Ω → X` is the mixture, with the weights `P (A i)`, of its
conditional laws given the `A i`; so for almost everywhere measurable `U, V : Ω → X`,
`W_p(Law U, Law V) ^ p ≤ ∑ i, P (A i) W_p(Law(U | A i), Law(V | A i)) ^ p`.

This is the case of a finite mixing space of the convexity of the optimal transport cost
(C. Villani, *Optimal transport, old and new*, Theorem 4.8), for the cost `d ^ p`. With finitely
many components no measurable selection of couplings is needed: couplings of the components that
are optimal up to `ε` mix to a coupling of the mixtures (`isCoupling_mixture`), whose cost is the
weighted sum of theirs.

## Main definitions

* `mixture`: the mixture `∑ i, w i • ν i` of finitely many probability measures with weights
  `w i ≥ 0` summing to `1`.

## Main results

* `wasserstein_rpow_mixture_and_partition_le`: on the real line, for `p ≥ 1`, the bound for
  mixtures with common weights and its form for the conditional laws on the cells of a partition
  into events of positive probability.

## Implementation notes

The second item of `wasserstein_rpow_mixture_and_partition_le` quantifies over probability spaces
`Ω : Type u`, so a use of its first item alone leaves the universe `u` undetermined. The two items
are therefore also stated on their own, as theorems without docstrings, on every (pseudo-)extended
metric space and for every `p > 0`: `wasserstein_rpow_mixture_le` for mixtures, and
`wasserstein_rpow_map_le_sum_cond` for the conditional laws of almost everywhere measurable random
elements. The decomposition of a law along a partition is `map_eq_sum_smul_map_cond`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal

open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)

namespace MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

universe u

section Mixture

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ι : Type*} [Fintype ι]

/-- **Mixture of probability measures.** For weights `w : ι → ℝ≥0` on a finite type `ι` with
`∑ i, w i = 1` and probability measures `ν i` on a measurable space `X`, `mixture w hw ν` is the
probability measure `∑ i, w i • ν i`, which gives each set `s ⊆ X` the mass `∑ i, w i * ν i s`.

Source: C. Villani, *Optimal transport, old and new* (lecture notes for the 2005 Saint-Flour
Probability Summer School; title page dated June 13, 2008), Theorem 4.8, p. 59, which concerns the
measures `∫ μ_θ λ(dθ)` obtained from a measurable family `θ ↦ μ_θ` of probability measures over a
probability space `(Θ, λ)`; `mixture w hw ν` is the case where `Θ` is the finite type `ι` and `λ`
gives each `i` the mass `w i`. -/
noncomputable def mixture (w : ι → ℝ≥0) (hw : ∑ i, w i = 1) (ν : ι → ProbabilityMeasure X) :
    ProbabilityMeasure X :=
  ⟨∑ i, w i • (ν i : Measure X), ⟨by
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ]
    simp [← ENNReal.ofNNReal_finsetSum, hw]⟩⟩

@[simp]
theorem toMeasure_mixture (w : ι → ℝ≥0) (hw : ∑ i, w i = 1) (ν : ι → ProbabilityMeasure X) :
    (mixture w hw ν : Measure X) = ∑ i, w i • (ν i : Measure X) :=
  rfl

-- The integral of a function `f : X → [0, ∞]` against a mixture is the weighted sum of its
-- integrals against the components.
theorem lintegral_mixture (w : ι → ℝ≥0) (hw : ∑ i, w i = 1) (ν : ι → ProbabilityMeasure X)
    (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂(mixture w hw ν : Measure X) =
      ∑ i, (w i : ℝ≥0∞) * ∫⁻ x, f x ∂(ν i : Measure X) := by
  rw [toMeasure_mixture, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]

-- Mixing couplings `π i` of `μ i` and `ν i` with common weights gives a coupling of the mixtures.
theorem isCoupling_mixture (w : ι → ℝ≥0) (hw : ∑ i, w i = 1) {μ : ι → ProbabilityMeasure X}
    {ν : ι → ProbabilityMeasure Y} {π : ι → ProbabilityMeasure (X × Y)}
    (h : ∀ i, IsCoupling (μ i) (ν i) (π i)) :
    IsCoupling (mixture w hw μ) (mixture w hw ν) (mixture w hw π) := by
  constructor
  · ext s hs
    rw [Measure.map_apply measurable_fst hs]
    simp only [toMeasure_mixture, FunLike.coe_sum, Finset.sum_apply, smul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(h i).1, Measure.map_apply measurable_fst hs]
  · ext s hs
    rw [Measure.map_apply measurable_snd hs]
    simp only [toMeasure_mixture, FunLike.coe_sum, Finset.sum_apply, smul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(h i).2, Measure.map_apply measurable_snd hs]

end Mixture

section Convexity

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] {ι : Type*} [Fintype ι]

-- For `p ≠ 0`, the `p`-th power of `W_p(μ, ν)` is the optimal transport cost of order `p`.
theorem wasserstein_rpow_eq_transportCost {p : ℝ} (hp : p ≠ 0) (μ ν : ProbabilityMeasure X) :
    wasserstein p μ ν ^ p = transportCost p μ ν := by
  rw [wasserstein, ← ENNReal.rpow_mul, one_div_mul_cancel hp, ENNReal.rpow_one]

-- For `p > 0`, weights `w i ≥ 0` summing to `1` and probability measures `ν i, μ i` on a
-- (pseudo-)extended metric space with a σ-algebra:
-- `W_p(∑ i, w i ν i, ∑ i, w i μ i) ^ p ≤ ∑ i, w i W_p(ν i, μ i) ^ p` in `[0, ∞]`, where
-- `0 · ∞ = 0`.
theorem wasserstein_rpow_mixture_le {p : ℝ} (hp : 0 < p) (w : ι → ℝ≥0) (hw : ∑ i, w i = 1)
    (ν μ : ι → ProbabilityMeasure X) :
    wasserstein p (mixture w hw ν) (mixture w hw μ) ^ p ≤
      ∑ i, (w i : ℝ≥0∞) * wasserstein p (ν i) (μ i) ^ p := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  -- For each `i`, a coupling of `ν i` and `μ i` whose cost exceeds `W_p(ν i, μ i) ^ p` by at
  -- most `ε`.
  have hex : ∀ i, ∃ π : ProbabilityMeasure (X × X), IsCoupling (ν i) (μ i) π ∧
      ∫⁻ z, edist z.1 z.2 ^ p ∂(π : Measure (X × X)) ≤ wasserstein p (ν i) (μ i) ^ p + ε := by
    intro i
    rw [wasserstein_rpow_eq_transportCost hp.ne']
    by_cases htop : transportCost p (ν i) (μ i) = ⊤
    · exact ⟨(ν i).prod (μ i), isCoupling_prod _ _, by simp [htop]⟩
    · have hlt : transportCost p (ν i) (μ i) < transportCost p (ν i) (μ i) + ε :=
        ENNReal.lt_add_right htop (ENNReal.coe_ne_zero.2 hε.ne')
      obtain ⟨π, hπ⟩ := iInf_lt_iff.1 hlt
      obtain ⟨hc, hcost⟩ := iInf_lt_iff.1 hπ
      exact ⟨π, hc, hcost.le⟩
  choose π hπ hcost using hex
  calc wasserstein p (mixture w hw ν) (mixture w hw μ) ^ p
      ≤ ((∫⁻ z, edist z.1 z.2 ^ p ∂(mixture w hw π : Measure (X × X))) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow (wasserstein_le_of_isCoupling hp.le (isCoupling_mixture w hw hπ))
          hp.le
    _ = ∫⁻ z, edist z.1 z.2 ^ p ∂(mixture w hw π : Measure (X × X)) := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    _ = ∑ i, (w i : ℝ≥0∞) * ∫⁻ z, edist z.1 z.2 ^ p ∂(π i : Measure (X × X)) :=
        lintegral_mixture w hw π _
    _ ≤ ∑ i, (w i : ℝ≥0∞) * (wasserstein p (ν i) (μ i) ^ p + ε) := by
        gcongr with i
        exact hcost i
    _ = ∑ i, (w i : ℝ≥0∞) * wasserstein p (ν i) (μ i) ^ p + ε := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum,
          hw, ENNReal.coe_one, one_mul]

end Convexity

section Partition

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]

-- If the measurable sets `A i` partition `Ω`, then `P t = ∑ i, P (t ∩ A i)` for every set `t`, as
-- `P` is the sum of its restrictions to the `A i`.
private theorem measure_eq_sum_inter (P : Measure Ω) {A : ι → Set Ω}
    (hAm : ∀ i, MeasurableSet (A i)) (hAd : Pairwise (Disjoint on A))
    (hAu : ⋃ i, A i = Set.univ) (t : Set Ω) :
    P t = ∑ i, P (t ∩ A i) := by
  have h : P = ∑ i, P.restrict (A i) := by
    rw [← Measure.sum_fintype, ← Measure.restrict_iUnion hAd hAm, hAu, Measure.restrict_univ]
  conv_lhs => rw [h]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Measure.restrict_apply' (hAm i)

-- Law of total probability for laws: if the measurable sets `A i` partition `Ω`, `P` is a finite
-- measure and `U` is almost everywhere measurable, then `P.map U = ∑ i, P (A i) • (P[|A i]).map U`.
theorem map_eq_sum_smul_map_cond {X : Type*} [MeasurableSpace X] (P : Measure Ω)
    [IsFiniteMeasure P] {A : ι → Set Ω} (hAm : ∀ i, MeasurableSet (A i))
    (hAd : Pairwise (Disjoint on A)) (hAu : ⋃ i, A i = Set.univ) {U : Ω → X}
    (hU : AEMeasurable U P) :
    P.map U = ∑ i, P (A i) • (P[|A i]).map U := by
  ext s hs
  rw [Measure.map_apply_of_aemeasurable hU hs, measure_eq_sum_inter P hAm hAd hAu]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (hU.mono_ac cond_absolutelyContinuous) hs, mul_comm,
    cond_mul_eq_inter (hAm i), Set.inter_comm]

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

-- For `p > 0`, a probability space `(Ω, P)`, measurable sets `A i` partitioning `Ω`, almost
-- everywhere measurable `U, V : Ω → X` and probability measures `νA i, μA i` equal to the
-- conditional laws `(P[|A i]).map U` and `(P[|A i]).map V`:
-- `W_p(P.map U, P.map V) ^ p ≤ ∑ i, P (A i) W_p(νA i, μA i) ^ p`. The hypotheses force
-- `P (A i) ≠ 0`, as `P[|A i] = 0` otherwise.
theorem wasserstein_rpow_map_le_sum_cond {p : ℝ} (hp : 0 < p) (P : ProbabilityMeasure Ω)
    {A : ι → Set Ω} (hAm : ∀ i, MeasurableSet (A i)) (hAd : Pairwise (Disjoint on A))
    (hAu : ⋃ i, A i = Set.univ) {U V : Ω → X} (hU : AEMeasurable U (P : Measure Ω))
    (hV : AEMeasurable V (P : Measure Ω)) {νA μA : ι → ProbabilityMeasure X}
    (hνA : ∀ i, (νA i : Measure X) = ((P : Measure Ω)[|A i]).map U)
    (hμA : ∀ i, (μA i : Measure X) = ((P : Measure Ω)[|A i]).map V) :
    wasserstein p (P.map U) (P.map V) ^ p ≤
      ∑ i, (P (A i) : ℝ≥0∞) * wasserstein p (νA i) (μA i) ^ p := by
  have hw : ∑ i, P (A i) = 1 := by
    have h := measure_eq_sum_inter (P : Measure Ω) hAm hAd hAu Set.univ
    simp only [Set.univ_inter, measure_univ] at h
    apply ENNReal.coe_injective
    rw [ENNReal.ofNNReal_finsetSum]
    simp_rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact h.symm
  -- The law of `W` is the mixture of its conditional laws with the weights `P (A i)`.
  have hmix : ∀ {W : Ω → X} {ρ : ι → ProbabilityMeasure X}, AEMeasurable W (P : Measure Ω) →
      (∀ i, (ρ i : Measure X) = ((P : Measure Ω)[|A i]).map W) →
      P.map W = mixture (fun i ↦ P (A i)) hw ρ := by
    intro W ρ hW hρ
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, toMeasure_mixture,
      map_eq_sum_smul_map_cond (P : Measure Ω) hAm hAd hAu hW]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hρ i, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, Measure.coe_nnreal_smul]
  rw [hmix hU hνA, hmix hV hμA]
  exact wasserstein_rpow_mixture_le hp _ hw νA μA

end Partition

/-- **Convexity of the Wasserstein cost of order `p` under mixtures and partitions.** Let `p ≥ 1`
be real, let `ι` be a finite type and write `W_p` for the Wasserstein distance `wasserstein p` of
order `p` between Borel probability measures on `ℝ`, which takes values in `[0, ∞]`. Then:

* for weights `w : ι → ℝ≥0` with `∑ i, w i = 1` and Borel probability measures `ν i, μ i` on `ℝ`,
  `W_p(∑ i, w i ν i, ∑ i, w i μ i) ^ p ≤ ∑ i, w i W_p(ν i, μ i) ^ p`, where the two mixtures are
  `mixture w hw ν` and `mixture w hw μ`;
* for every probability space `(Ω, P)`, events `A i` (`i : ι`) that partition `Ω` (measurable,
  pairwise disjoint, with union `Ω`) with `P (A i) > 0`, measurable `U, V : Ω → ℝ`, and Borel
  probability measures `νA i, μA i` on `ℝ` equal to the conditional laws `(P[|A i]).map U` and
  `(P[|A i]).map V` of `U` and `V` given `A i`,
  `W_p(P.map U, P.map V) ^ p ≤ ∑ i, P (A i) W_p(νA i, μA i) ^ p`, where `P.map U` and `P.map V` are
  the laws of `U` and `V`. (Such `νA i` and `μA i` exist because `P (A i) > 0`, which makes
  `P[|A i]` a probability measure; conversely the equalities force `P (A i) ≠ 0`.)

Products and sums are those of `[0, ∞]`, where `0 · ∞ = 0`: a component of weight `0` adds nothing,
even when its cost is infinite. No moment assumption is made. The two items are also the theorems
`wasserstein_rpow_mixture_le` and `wasserstein_rpow_map_le_sum_cond`, which hold for every `p > 0`
on every (pseudo-)extended metric space with a σ-algebra, the second for almost everywhere
measurable `U` and `V`.

Source: C. Villani, *Optimal transport, old and new* (lecture notes for the 2005 Saint-Flour
Probability Summer School; title page dated June 13, 2008), Theorem 4.8 (convexity of the optimal
cost), p. 59: on Polish spaces, for a lower semicontinuous cost `c` with `c(x, y) ≥ a(x) + b(y)` for
integrable `a, b`, and measurable families `θ ↦ μ_θ, ν_θ` of probability measures over a
probability space `(Θ, λ)`, the optimal cost between `∫ μ_θ λ(dθ)` and `∫ ν_θ λ(dθ)` is at most the
`λ`-average of the optimal costs between `μ_θ` and `ν_θ`. The first item is its case of `Θ = ι`,
with the mass `w i` at each `i`, and of the cost `|s - t| ^ p`, whose optimal cost is `W_p ^ p` by
Definition 6.1, p. 105. The proof here mixes couplings of the components that are optimal up to
`ε`, so it uses neither optimal couplings nor a measurable selection of them. The second item is
derived here from the first, as `P.map U = ∑ i, P (A i) • (P[|A i]).map U`. -/
theorem wasserstein_rpow_mixture_and_partition_le {p : ℝ} (hp : 1 ≤ p) {ι : Type*} [Fintype ι] :
    (∀ (w : ι → ℝ≥0) (hw : ∑ i, w i = 1) (ν μ : ι → ProbabilityMeasure ℝ),
      wasserstein p (mixture w hw ν) (mixture w hw μ) ^ p ≤
        ∑ i, (w i : ℝ≥0∞) * wasserstein p (ν i) (μ i) ^ p) ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (A : ι → Set Ω),
      (∀ i, MeasurableSet (A i)) → Pairwise (Disjoint on A) → ⋃ i, A i = Set.univ →
      (∀ i, 0 < P (A i)) → ∀ {U V : Ω → ℝ}, Measurable U → Measurable V →
      ∀ (νA μA : ι → ProbabilityMeasure ℝ),
        (∀ i, (νA i : Measure ℝ) = ((P : Measure Ω)[|A i]).map U) →
        (∀ i, (μA i : Measure ℝ) = ((P : Measure Ω)[|A i]).map V) →
        wasserstein p (P.map U) (P.map V) ^ p ≤
          ∑ i, (P (A i) : ℝ≥0∞) * wasserstein p (νA i) (μA i) ^ p :=
  ⟨fun w hw ν μ ↦ wasserstein_rpow_mixture_le (zero_lt_one.trans_le hp) w hw ν μ,
    fun P _ hAm hAd hAu _ _ _ hU hV _ _ hνA hμA ↦
      wasserstein_rpow_map_le_sum_cond (zero_lt_one.trans_le hp) P hAm hAd hAu hU.aemeasurable
        hV.aemeasurable hνA hμA⟩

end MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
