/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.Real

/-!
# Observed agreement probability of two independent base calls

Two reads cover one position of a fragment whose true base is `t`. Their base calls `X` and `Y`
are independent given `t`, `X` is wrong with probability `e_x` and `Y` with probability `e_y`,
and a wrong call is equally likely to be each of the three bases other than `t`. Then the two
calls agree with probability `(1 - e_x)(1 - e_y) + e_x e_y / 3`: both are right, or both are wrong
and are the same one of the three other bases, which has probability `3 (e_x / 3)(e_y / 3)`, while
a right call and a wrong call never agree. They disagree with probability
`e_x + e_y - (4/3) e_x e_y`, and Bayes' rule gives the probability that the shared call of two
agreeing calls is the true base.

The bases are `Fin 4`, in the order `A, C, G, T`, as in
`Domains.Biology.StatisticalGenetics.ReadMixtureContamination`.

## Main results

* `measureReal_eq_and_ne_and_cond_eq`: the probabilities that two independent base calls agree
  and disagree, and the probability that their shared call is the true base given that they agree.

## References

* J. Zhang, K. Kobert, T. Flouri and A. Stamatakis, "PEAR: a fast and accurate Illumina
  Paired-End reAd mergeR", *Bioinformatics* 30(5) (2014), 614–620, Section 2.1.
  https://doi.org/10.1093/bioinformatics/btt593
* A. P. Masella, A. K. Bartram, J. M. Truszkowski, D. G. Brown and J. D. Neufeld, "PANDAseq:
  paired-end assembler for illumina sequences", *BMC Bioinformatics* 13 (2012), 31, section
  "Implementation". https://doi.org/10.1186/1471-2105-13-31
-/

open MeasureTheory ProbabilityTheory

namespace Domains.Biology.ComputationalBiology.BaseCallAgreement

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

-- The law of a call that is wrong with probability `e`, with equally likely wrong bases: the true
-- base `t` has probability `1 - e`, and each of the three other bases `e / 3`.
private lemma measureReal_preimage_singleton [IsProbabilityMeasure μ] {X : Ω → Fin 4} {t : Fin 4}
    {e : ℝ} (hX : Measurable X) (he : μ.real {ω | X ω ≠ t} = e)
    (hu : ∀ b c, b ≠ t → c ≠ t → μ.real {ω | X ω = b} = μ.real {ω | X ω = c}) (b : Fin 4) :
    μ.real (X ⁻¹' {b}) = if b = t then 1 - e else e / 3 := by
  split_ifs with hb
  · subst hb
    have hc : {ω | X ω ≠ b} = (X ⁻¹' {b})ᶜ := by
      ext ω
      simp
    rw [← he, hc, probReal_compl_eq_one_sub (hX (measurableSet_singleton b)), sub_sub_cancel]
  · -- The error probability is the sum of the probabilities of the three wrong bases, all equal.
    have hne : {ω | X ω ≠ t} = X ⁻¹' ↑(Finset.univ.erase t) := by
      ext ω
      simp
    have hu' : ∀ c ∈ Finset.univ.erase t, μ.real (X ⁻¹' {c}) = μ.real (X ⁻¹' {b}) :=
      fun c hc ↦ hu c b (Finset.ne_of_mem_erase hc) hb
    have hsum : μ.real {ω | X ω ≠ t} = 3 * μ.real (X ⁻¹' {b}) := by
      rw [hne, ← sum_measureReal_preimage_singleton _ fun c _ ↦ hX (measurableSet_singleton c),
        Finset.sum_congr rfl hu', Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [← he, hsum]
    ring

-- Independent calls: `P(X = b, Y = c) = P(X = b) P(Y = c)`.
private lemma measureReal_inter_preimage {X Y : Ω → Fin 4} (hXY : IndepFun X Y μ) (b c : Fin 4) :
    μ.real (X ⁻¹' {b} ∩ Y ⁻¹' {c}) = μ.real (X ⁻¹' {b}) * μ.real (Y ⁻¹' {c}) := by
  simp only [measureReal_def, hXY.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton b)
    (measurableSet_singleton c), ENNReal.toReal_mul]

-- Two independent calls agree with probability `∑ b, P(X = b) P(Y = b)`.
private lemma measureReal_eq_eq_sum [IsFiniteMeasure μ] {X Y : Ω → Fin 4} (hX : Measurable X)
    (hY : Measurable Y) (hXY : IndepFun X Y μ) :
    μ.real {ω | X ω = Y ω} = ∑ b, μ.real (X ⁻¹' {b}) * μ.real (Y ⁻¹' {b}) := by
  have hset : {ω | X ω = Y ω} = ⋃ b ∈ (Finset.univ : Finset (Fin 4)), X ⁻¹' {b} ∩ Y ⁻¹' {b} := by
    ext ω
    simp [eq_comm]
  rw [hset, measureReal_biUnion_finset]
  · exact Finset.sum_congr rfl fun b _ ↦ measureReal_inter_preimage hXY b b
  · intro b _ c _ hbc
    exact Set.disjoint_left.2 fun ω h₁ h₂ ↦ hbc (h₁.1.symm.trans h₂.1)
  · exact fun b _ ↦ (hX (measurableSet_singleton b)).inter (hY (measurableSet_singleton b))

-- A sum over `Fin 4` of one value at `t` and another at the three other bases.
private lemma sum_fin_four_ite (t : Fin 4) (a c : ℝ) :
    ∑ b : Fin 4, (if b = t then a else c) = a + 3 * c := by
  fin_cases t <;> simp [Fin.sum_univ_four] <;> ring

/-- **Observed agreement probability of two independent base calls.** Two reads cover one
position whose true base is `t`, one of the four bases `Fin 4` (in the order `A, C, G, T`). Their
calls are random variables `X, Y : Ω → Fin 4` on a probability space `(Ω, μ)` that models the
calls given the true base `t`, and they are independent under `μ`. The call `X` is wrong with
probability `e_x = P(X ≠ t)` and `Y` with probability `e_y = P(Y ≠ t)`, so `e_x, e_y ∈ [0, 1]`, and
a wrong call is uniformly distributed over the three bases other than `t`: these three bases are
equally likely values of `X`, and of `Y`. Then

1. `P(X = Y) = (1 - e_x)(1 - e_y) + e_x e_y / 3`;
2. `P(X ≠ Y) = e_x + e_y - (4/3) e_x e_y`;
3. `P(X = t | X = Y) = (1 - e_x)(1 - e_y) / ((1 - e_x)(1 - e_y) + e_x e_y / 3)`.

Here `P` is `μ.real`, and `P(· | X = Y)` is `ProbabilityTheory.cond`, the conditional measure given
the event `X = Y`. If `P(X = Y) = 0`, conditioning on it gives the zero measure and `x / 0 = 0`, so
both sides of 3 are `0`. If the true base is itself random, a random variable `T` under a
probability measure `ν` with `ν(T = t) > 0`, the theorem applies to `μ = ν[|T = t]`, under which
independence and probabilities are those given `T = t`.

Sources: J. Zhang, K. Kobert, T. Flouri and A. Stamatakis, "PEAR: a fast and accurate Illumina
Paired-End reAd mergeR", *Bioinformatics* 30(5) (2014), 614–620, Section 2.1
(<https://doi.org/10.1093/bioinformatics/btt593>), which obtains the error probability of each call
from its quality score and takes the errors of the two calls to be independent events; A. P.
Masella, A. K. Bartram, J. M. Truszkowski, D. G. Brown and J. D. Neufeld, "PANDAseq: paired-end
assembler for illumina sequences", *BMC Bioinformatics* 13 (2012), 31, section "Implementation"
(<https://doi.org/10.1186/1471-2105-13-31>), which takes sequencing errors to be independent and to
give each of the three other bases with equal probability, and computes the probability that the
true bases behind two matching calls match as `(1 - ε_X)(1 - ε_Y) + ε_X ε_Y / 3`, the formula of 1
with the roles of the true and the called bases exchanged. -/
public theorem measureReal_eq_and_ne_and_cond_eq [IsProbabilityMeasure μ] {X Y : Ω → Fin 4}
    {t : Fin 4} {ex ey : ℝ} (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y μ)
    (hex : μ.real {ω | X ω ≠ t} = ex) (hey : μ.real {ω | Y ω ≠ t} = ey)
    (hXu : ∀ b c, b ≠ t → c ≠ t → μ.real {ω | X ω = b} = μ.real {ω | X ω = c})
    (hYu : ∀ b c, b ≠ t → c ≠ t → μ.real {ω | Y ω = b} = μ.real {ω | Y ω = c}) :
    μ.real {ω | X ω = Y ω} = (1 - ex) * (1 - ey) + ex * ey / 3 ∧
      μ.real {ω | X ω ≠ Y ω} = ex + ey - 4 / 3 * ex * ey ∧
      (μ[|{ω | X ω = Y ω}]).real {ω | X ω = t} =
        (1 - ex) * (1 - ey) / ((1 - ex) * (1 - ey) + ex * ey / 3) := by
  have hpX := measureReal_preimage_singleton hX hex hXu
  have hpY := measureReal_preimage_singleton hY hey hYu
  have hS : MeasurableSet {ω | X ω = Y ω} := measurableSet_eq_fun hX hY
  -- Agreement: both calls right, or both wrong with the same wrong base.
  have heq : μ.real {ω | X ω = Y ω} = (1 - ex) * (1 - ey) + ex * ey / 3 := by
    rw [measureReal_eq_eq_sum hX hY hXY]
    simp only [hpX, hpY, ite_mul_ite, sum_fin_four_ite]
    ring
  refine ⟨heq, ?_, ?_⟩
  · have hc : {ω | X ω ≠ Y ω} = {ω | X ω = Y ω}ᶜ := by
      ext ω
      simp
    rw [hc, probReal_compl_eq_one_sub hS, heq]
    ring
  · -- Bayes' rule: two calls agree on the true base exactly when both are right.
    have hinter : {ω | X ω = Y ω} ∩ {ω | X ω = t} = X ⁻¹' {t} ∩ Y ⁻¹' {t} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨h.2, h.1.symm.trans h.2⟩, fun h ↦ ⟨h.1.trans h.2.symm, h.1⟩⟩
    have hcond : (μ[|{ω | X ω = Y ω}]).real {ω | X ω = t} =
        μ.real ({ω | X ω = Y ω} ∩ {ω | X ω = t}) / μ.real {ω | X ω = Y ω} := by
      rw [measureReal_def, cond_apply hS, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
      rfl
    rw [hcond, hinter, measureReal_inter_preimage hXY, hpX, hpY, heq, ite_eq_left rfl,
      ite_eq_left rfl]

end Domains.Biology.ComputationalBiology.BaseCallAgreement
