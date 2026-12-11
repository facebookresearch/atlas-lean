/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import MathlibExt.Probability.Median
public import MathlibExt.Probability.PoissonWeakConvergence
import MathlibExt.Probability.BernoulliSumPmf

/-!
# Exact two-sided sign test for a median

`WantedExt.Probability.ExactTwoSidedSignTestWanted.positiveCount` counts sample differences
strictly above the hypothesized median, and
`WantedExt.Probability.ExactTwoSidedSignTestWanted.twoSidedPValue`
is the binomial distance-tail probability.

## Main results

* `WantedExt.Probability.ExactTwoSidedSignTestWanted.hasLaw_positiveCount_and_twoSidedPValue`:
  for `n ≥ 1`, independent measurable differences on a probability space with a common
  atomless probability law and a population median give a fair binomial count and the
  exact two-sided binomial sum.

## Sources

C. Geyer, *Nonparametric Tests and Confidence Intervals*, §§1.1–1.2,
https://www.stat.umn.edu/geyer/old03/5102/notes/rank.pdf;
Penn State STAT 500, Lesson 11, “The Sign Test”,
https://online.stat.psu.edu/stat500/Lesson11.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.PoissonWeakConvergence (binomialProbMeasure)

namespace WantedExt.Probability.ExactTwoSidedSignTestWanted

/-- Number of sample differences strictly above the hypothesized median. -/
noncomputable def positiveCount {n : ℕ} (x : Fin n → ℝ) (m₀ : ℝ) : ℕ :=
  (Finset.univ.filter fun i => m₀ < x i).card

/-- For natural numbers $n$ and $s$, let $B$ have the binomial distribution with $n$ trials and
success probability $1/2$. The exact two-sided sign-test p-value is $\Pr(|2B-n|\ge |2s-n|)$. -/
noncomputable def twoSidedPValue (n s : ℕ) : ℝ :=
  (binomialProbMeasure n ⟨1 / 2, by norm_num⟩ : Measure ℝ).real
    {x | |2 * x - (n : ℝ)| ≥ |2 * (s : ℝ) - (n : ℝ)|}

private lemma median_strict_tail (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν]
    (m₀ : ℝ) (hMedian : IsMedian ν m₀) : ν.real (Set.Ioi m₀) = 1 / 2 := by
  have : NullSingletonClass ν :=
    ⟨fun x => bot_unique (not_lt.mp fun h =>
      NoAtoms.not_isAtom {x} (Measure.isAtom_singleton_iff.mpr h))⟩
  have hcomp : ν.real (Set.Ioi m₀) = 1 - ν.real (Set.Iic m₀) := by
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have heq : ν.real (Set.Ioi m₀) = ν.real (Set.Ici m₀) :=
    congrArg ENNReal.toReal (measure_congr Ioi_ae_eq_Ici)
  linarith [hMedian.1, hMedian.2]

private lemma positiveCount_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (D : Fin n → Ω → ℝ)
    (hMeas : ∀ i, Measurable (D i)) (hIndep : iIndepFun D μ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν]
    (hLaw : ∀ i, HasLaw (D i) ν μ) (m₀ : ℝ) (hMedian : IsMedian ν m₀) :
    HasLaw (fun ω => (positiveCount (fun i => D i ω) m₀ : ℝ))
      (binomialProbMeasure n ⟨1 / 2, by norm_num⟩ : Measure ℝ) μ := by
  classical
  let f : ℝ → ℕ := (Set.Ioi m₀).indicator 1
  have hf : Measurable f := measurable_const.indicator measurableSet_Ioi
  have hfLaw : HasLaw f (bernoulliMeasure 1 0 ⟨1 / 2, by norm_num⟩) ν := by
    simpa only [median_strict_tail ν m₀ hMedian] using
      (hasLaw_indicator_one_bernoulliMeasure (M := ℕ) (P := ν) (s := Set.Ioi m₀)
        measurableSet_Ioi.nullMeasurableSet)
  let X : Fin n → Ω → ℕ := fun i ω => f (D i ω)
  have hXMeas : ∀ i, Measurable (X i) := fun i => hf.comp (hMeas i)
  have hXIndep : iIndepFun X μ := hIndep.comp (fun _ => f) (fun _ => hf)
  have hBernoulli : ∀ i, IsBernoulliRV (X i) μ (1 / 2) :=
    fun i => ⟨by norm_num, hfLaw.fun_comp (hLaw i)⟩
  have hSum : Measurable (fun ω => ∑ i, X i ω) := by fun_prop
  have hNat : HasLaw (fun ω => ∑ i, X i ω) (binomial n ⟨1 / 2, by norm_num⟩) μ := by
    refine ⟨hSum.aemeasurable, ?_⟩
    apply Measure.ext_of_measureReal_singleton
    intro j
    rw [map_measureReal_apply hSum (measurableSet_singleton _),
      binomial_real_singleton]
    exact bernoulli_sum_pmf_iid hBernoulli hXIndep hXMeas j
  have hcount : ∀ ω, positiveCount (fun i => D i ω) m₀ = ∑ i, X i ω := by
    intro ω
    rw [positiveCount, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp only [X, f, Set.indicator_apply, Set.mem_Ioi, Pi.one_apply]
  change HasLaw (fun ω => (positiveCount (fun i => D i ω) m₀ : ℝ))
    ((binomial n ⟨1 / 2, by norm_num⟩).map (Nat.cast : ℕ → ℝ)) μ
  simpa only [← hcount] using
    (hasLaw_map (P := binomial n ⟨1 / 2, by norm_num⟩)
      (X := (Nat.cast : ℕ → ℝ)) measurable_from_nat.aemeasurable).fun_comp hNat

private lemma twoSidedPValue_eq_sum (n s : ℕ) :
    twoSidedPValue n s = (2 : ℝ)⁻¹ ^ n *
      ∑ j ∈ (Finset.range (n + 1)).filter
        (fun j : ℕ => |2 * (j : ℝ) - (n : ℝ)| ≥ |2 * (s : ℝ) - (n : ℝ)|),
        (n.choose j : ℝ) := by
  classical
  let E : Set ℝ := {x | |2 * x - (n : ℝ)| ≥ |2 * (s : ℝ) - (n : ℝ)|}
  have hE : MeasurableSet E := by unfold E; measurability
  change ((binomial n ⟨1 / 2, by norm_num⟩).map (Nat.cast : ℕ → ℝ)).real E = _
  rw [← integral_indicator_one hE, integral_map_cast_binomial,
    ← Nat.range_succ_eq_Iic, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hmass : (n.choose j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (n - j) =
      (2 : ℝ)⁻¹ ^ n * (n.choose j : ℝ) := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_assoc,
      ← pow_add, Nat.add_sub_of_le hjn]
    simp only [one_div]
    ring
  change _ * E.indicator 1 (j : ℝ) = _
  rw [hmass]
  by_cases hjE : |2 * (j : ℝ) - (n : ℝ)| ≥ |2 * (s : ℝ) - (n : ℝ)| <;>
    simp [E, hjE]

/-- **Exact two-sided sign test for a median.** Let `D₁, …, Dₙ` be independent,
identically distributed measurable real differences on a probability space, with `n ≥ 1`
and continuous common law `ν`. Continuity is expressed by `NoAtoms ν`, so ties at the
hypothesized population median `m₀` have probability zero. If `IsMedian ν m₀`, the positive
count `S = #{i : Dᵢ > m₀}`, cast to `ℝ`, has the binomial law `Bin(n, 1/2)`.
For every observed count `0 ≤ s ≤ n`, its exact two-sided p-value is the probability
of `|2S - n| ≥ |2s - n|`, equivalently
`2⁻ⁿ ∑_{0 ≤ j ≤ n, |2j - n| ≥ |2s - n|} binom(n, j)`.
Measurability is explicit so these counts and events define random variables and probabilities.
The Bernoulli-sum ingredient is `ProbabilityTheory.bernoulli_sum_pmf_iid`.

Sources: C. Geyer, *Nonparametric Tests and Confidence Intervals*, §§1.1–1.2,
https://www.stat.umn.edu/geyer/old03/5102/notes/rank.pdf;
Penn State STAT 500, Lesson 11, “The Sign Test”,
https://online.stat.psu.edu/stat500/Lesson11. -/
public theorem hasLaw_positiveCount_and_twoSidedPValue
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) (D : Fin n → Ω → ℝ)
    (hMeas : ∀ i, Measurable (D i)) (hIndep : iIndepFun D μ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν]
    (hLaw : ∀ i, HasLaw (D i) ν μ) (m₀ : ℝ) (hMedian : IsMedian ν m₀) :
    HasLaw (fun ω => (positiveCount (fun i => D i ω) m₀ : ℝ))
      (binomialProbMeasure n ⟨1 / 2, by norm_num⟩ : Measure ℝ) μ ∧
    ∀ s : ℕ, s ≤ n →
      μ.real {ω | |2 * (positiveCount (fun i => D i ω) m₀ : ℝ) - (n : ℝ)| ≥
        |2 * (s : ℝ) - (n : ℝ)|} = twoSidedPValue n s ∧
      twoSidedPValue n s = (2 : ℝ)⁻¹ ^ n *
        ∑ j ∈ (Finset.range (n + 1)).filter
          (fun j : ℕ => |2 * (j : ℝ) - (n : ℝ)| ≥ |2 * (s : ℝ) - (n : ℝ)|),
          (n.choose j : ℝ)
    := by
  by_cases hn0 : n = 0
  · omega
  have hCount := positiveCount_hasLaw μ D hMeas hIndep ν hLaw m₀ hMedian
  refine ⟨hCount, ?_⟩
  intro s _
  refine ⟨?_, twoSidedPValue_eq_sum n s⟩
  exact hCount.measureReal_eq (p := fun x : ℝ =>
    |2 * x - (n : ℝ)| ≥ |2 * (s : ℝ) - (n : ℝ)|) (by measurability)

end WantedExt.Probability.ExactTwoSidedSignTestWanted
