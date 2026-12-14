/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! # Poisson random measures with σ-finite intensity -/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

-- Fixed finite lower tails vanish as the Poisson parameter tends to infinity.
private lemma poisson_lower_tail {r : ℕ → ℝ≥0} (hr : Tendsto (fun n ↦ (r n : ℝ)) atTop atTop)
    (k : ℕ) : Tendsto (fun n ↦ (poissonMeasure (r n)).real (Set.Iic k)) atTop (𝓝 0) := by
  have h (j : ℕ) : Tendsto (fun n ↦ (poissonMeasure (r n)).real {j}) atTop (𝓝 0) := by
    simpa only [poissonMeasure_real_singleton, mul_comm, zero_div, Function.comp_def] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp hr).div_const (j.factorial : ℝ)
  simpa only [sum_measureReal_singleton, Finset.coe_Iic, Finset.sum_const_zero] using
    tendsto_finsetSum (Finset.Iic k) (fun j _ ↦ h j)

/-- **Infinite counts from finite Poisson marginals.** Suppose $\mu$ is σ-finite and $N$ takes
values in the measures on the same space. If $N(B)$ has Poisson law of mean $\mu(B)$ for every
measurable $B$ of finite intensity, then $N(A)=\infty$ almost surely for each measurable $A$
with $\mu(A)=\infty$. Independence of counts is not required.

Source: P. Sousi, *Advanced Probability* (2011), [§7.1, convention before Proposition 7.1 and
count law before Theorem 7.3](http://www.statslab.cam.ac.uk/~ps422/lectures.pdf#page=71),
uses a point mass at infinity for an infinite Poisson parameter. The implication from finite
marginals alone, without independence, is derived here for each fixed $A$; its exceptional
null set may depend on $A$. -/
public theorem ae_eq_top_of_poisson_finite_counts {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Measure E)
    (hlaw : ∀ B : Set E, MeasurableSet B → μ B < ∞ → HasLaw (fun ω ↦ N ω B)
      ((poissonMeasure (μ B).toNNReal).map (fun j : ℕ ↦ (j : ℝ≥0∞))) P)
    {A : Set E} (hA : MeasurableSet A) (hInf : μ A = ∞) : ∀ᵐ ω ∂P, N ω A = ∞ := by
  let B := fun n ↦ A ∩ spanningSets μ n
  have hB (n) : MeasurableSet (B n) := hA.inter (measurableSet_spanningSets ..)
  have hfin (n) : μ (B n) < ∞ :=
    (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)
  have hlim : Tendsto (fun n ↦ μ (B n)) atTop (𝓝 ∞) := by
    have hm : Monotone B := fun n m h ↦ inter_subset_inter_right A (monotone_spanningSets μ h)
    simpa only [Function.comp_def, B, ← inter_iUnion, iUnion_spanningSets, inter_univ, hInf] using
      tendsto_measure_iUnion_atTop (μ := μ) hm
  have hr : Tendsto (fun n ↦ (μ (B n)).toReal) atTop atTop := by
    apply ENNReal.tendsto_ofReal_nhds_top.mp
    exact hlim.congr fun n ↦ (ENNReal.ofReal_toReal (hfin n).ne).symm
  have hcut (k : ℕ) : ∀ᵐ ω ∂P, ¬ N ω A ≤ k := by
    apply (measure_eq_zero_iff_ae_notMem (s := {ω | N ω A ≤ k})).mp
    apply (measureReal_eq_zero_iff (measure_ne_top P _)).mp; apply le_antisymm _ measureReal_nonneg
    apply ge_of_tendsto (poisson_lower_tail (r := fun n ↦ (μ (B n)).toNNReal) hr k)
    apply Eventually.of_forall; intro n
    calc P.real {ω | N ω A ≤ k} ≤ P.real {ω | N ω (B n) ≤ k} :=
          measureReal_mono fun ω h ↦ (measure_mono inter_subset_left).trans h
         _ = _ := by
           rw [(hlaw _ (hB n) (hfin n)).measureReal_eq (p := fun z ↦ z ≤ k) measurableSet_Iic,
             measureReal_def]
           let ν := poissonMeasure (μ (B n)).toNNReal
           change (ν.map (Nat.cast : ℕ → ℝ≥0∞) (Iic (k : ℝ≥0∞))).toReal = (ν (Iic k)).toReal
           rw [Measure.map_apply .of_discrete measurableSet_Iic]; congr 2
           ext j; change (j : ℝ≥0∞) ≤ k ↔ j ≤ k; exact Nat.cast_le
  filter_upwards [ae_all_iff.mpr hcut] with ω h
  by_contra hn; obtain ⟨j, hj⟩ := ENNReal.exists_nat_gt hn; exact h j hj.le

/-- **Poisson random measure with σ-finite intensity.** For a σ-finite intensity $\mu$ and a
probability law $P$, this predicate characterizes random measures whose evaluations on measurable
sets are measurable and whose samples are countable sums of finite integer-valued measures.
On each measurable set $A$ of finite intensity the count has Poisson law of mean $\mu(A)$;
on each measurable set of infinite intensity the count is almost surely infinite. Counts on every
finite family of pairwise disjoint measurable sets are jointly independent.

Source: P. Sousi, *Advanced Probability* (2011), [§7.1, definition before Theorem 7.3 and
its existence proof, (7.1)](http://www.statslab.cam.ac.uk/~ps422/lectures.pdf#page=71),
defines the counts for σ-finite intensity by their Poisson laws and independence on disjoint
sets, with the infinite-parameter convention given before Proposition 7.1. The construction
sums finite counting measures; requiring such a decomposition for every sample is explicit
here, not a separate clause of Sousi's definition. -/
@[expose] public def IsPoissonRandomMeasure {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (P : Measure Ω) [IsProbabilityMeasure P] :
    { predicate : (Ω → Measure E) → Prop //
      ∀ N : Ω → Measure E, predicate N ↔
        (∀ A : Set E, MeasurableSet A → Measurable (fun ω ↦ N ω A)) ∧
        (∀ ω : Ω, ∃ (ι : Type*) (_ : Countable ι) (ν : ι → Measure E),
          (∀ i, IsFiniteMeasure (ν i)) ∧
          (∀ (i : ι) (A : Set E), MeasurableSet A →
            ∃ n : ℕ, ν i A = (n : ℝ≥0∞)) ∧
          N ω = Measure.sum ν) ∧
        (∀ A : Set E, MeasurableSet A → μ A < ∞ →
          HasLaw (fun ω ↦ N ω A)
            ((poissonMeasure (μ A).toNNReal).map (fun n : ℕ ↦ (n : ℝ≥0∞))) P) ∧
        (∀ A : Set E, MeasurableSet A → μ A = ∞ →
          ∀ᵐ ω ∂P, N ω A = ∞) ∧
        (∀ (k : ℕ) (A : Fin k → Set E), (∀ i, MeasurableSet (A i)) →
          Pairwise (fun i j ↦ Disjoint (A i) (A j)) →
          iIndepFun (fun i ω ↦ N ω (A i)) P) } := by
  refine ⟨fun N ↦ Measurable N ∧
    (∀ ω : Ω, ∃ (ι : Type _) (_ : Countable ι) (ν : ι → Measure E),
      (∀ i, IsFiniteMeasure (ν i)) ∧
      (∀ (i : ι) (A : Set E), MeasurableSet A →
        ∃ n : ℕ, ν i A = (n : ℝ≥0∞)) ∧
      N ω = Measure.sum ν) ∧
    (∀ A : Set E, MeasurableSet A → μ A < ∞ →
      HasLaw (fun ω ↦ N ω A)
        ((poissonMeasure (μ A).toNNReal).map (fun n : ℕ ↦ (n : ℝ≥0∞))) P) ∧
    (∀ (k : ℕ) (A : Fin k → Set E), (∀ i, MeasurableSet (A i)) →
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) →
      iIndepFun (fun i ω ↦ N ω (A i)) P), ?_⟩
  intro N; constructor
  · rintro ⟨hm, hc, hf, hi⟩
    exact ⟨fun A hA ↦ (Measure.measurable_coe hA).comp hm, hc, hf,
      fun _ hA hInf ↦ ae_eq_top_of_poisson_finite_counts μ P N hf hA hInf, hi⟩
  · rintro ⟨hm, hc, hf, _, hi⟩
    exact ⟨Measure.measurable_of_measurable_coe N hm, hc, hf, hi⟩

end ProbabilityTheory
