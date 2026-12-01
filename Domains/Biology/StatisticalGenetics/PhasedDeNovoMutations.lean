/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.PoissonCountSplitting
public import MathlibExt.Probability.Statistics.GLM.CountData.ExactTest

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Paternal fraction of phased de novo mutations

The germline de novo mutations of a proband in a parent–offspring trio are of paternal or maternal
origin, but only some of them can be phased, that is, assigned to their parent of origin.
Following Gao et al. (2019), the numbers of paternal and maternal de novo mutations of a proband
are independent Poisson counts `X_P ~ Po(λ_P)` and `X_M ~ Po(λ_M)`, and each mutation is phased
independently with the same probability `p`, whatever its origin. Then the phased paternal and
maternal counts `Y_P` and `Y_M` are independent Poisson counts with means `p * λ_P` and
`p * λ_M`, and given their total `Y_P + Y_M = n`, for every `n` of nonzero probability, the phased
paternal count is binomial with `n` trials and success probability `r = λ_P / (λ_P + λ_M)`, the
expected paternal share of the proband's de novo mutations, which does not involve `p`.

## Main definitions

* `phasingLaw λ p`: the joint law of a Poisson count `X ~ Po(λ)` of de novo mutations of one
  parental origin and the number `Y` of them that are phased, each independently with
  probability `p`: given `X = n`, `Y ~ Bin(n, p)`.
* `paternalShare λ_P λ_M`: the expected paternal share `r = λ_P / (λ_P + λ_M)` of de novo
  mutations, as an element of `[0, 1]` (`0` when `λ_P + λ_M = 0`).

## Main result

* `phased_counts_poisson_cond_binomial`: under a measure `μ`, let the paternal pair `(X_P, Y_P)`
  and the maternal pair `(X_M, Y_M)` of `ℕ`-valued random variables be independent, with laws
  `phasingLaw λ_P p` and `phasingLaw λ_M p`, and let `Y_P` and `Y_M` be measurable. Then `Y_P` and
  `Y_M` are independent with laws `Po(p * λ_P)` and `Po(p * λ_M)`; for every `n` with
  `μ(Y_P + Y_M = n) ≠ 0`, the law of `Y_P` given `Y_P + Y_M = n` is `Bin(n, r)` with
  `r = paternalShare λ_P λ_M`; and if `p > 0` and `λ_P + λ_M > 0`, then `μ(Y_P + Y_M = n) ≠ 0` for
  every `n`.

## Other results

* `map_snd_phasingLaw`: the phased count of `phasingLaw λ p` has law `Po(p * λ)` (Poisson
  thinning).
* `map_phasingLaw_eq_poissonBinomialSplit`: the law of the phased and the unphased counts is
  `ProbabilityTheory.poissonBinomialSplit λ p`.
* `phasingLaw_singleton`: the mass of `phasingLaw λ p` at `(n, k)` is `Po(λ){n} * Bin(n, p){k}`.

## Implementation notes

The model of one parent is the joint law of its count `X` and phased count `Y`. Independence of
the paternal and the maternal pairs states both that `X_P` and `X_M` are independent and that the
mutations of the two origins are phased independently; the common `p` says that the phasing
probability does not depend on the origin. Conversely, the phasing model of the source gives the
pairs exactly these laws and this independence.

The thinning step is `ProbabilityTheory.poissonBinomialSplit_eq_prod`, and the conditioning step
is `MathlibExt.Probability.Statistics.GLM.CountData.hasLaw_cond_binomial_libraryFraction`, whose
nuisance rate is here the phasing probability `p`. Rates are in `ℝ≥0` and `p` is in the unit
interval, so no sign hypotheses are needed. When `λ_P + λ_M = 0`, both phased counts vanish almost
surely, only the total `n = 0` has nonzero probability, and `Bin(0, r)` is the point mass at `0`
for every `r`.

## References

* Z. Gao, P. Moorjani, T. A. Sasani, B. S. Pedersen, A. R. Quinlan, L. B. Jorde, G. Amster and
  M. Przeworski, *Overlooked roles of DNA damage and maternal age in generating human germline
  mutations*, Proc. Natl. Acad. Sci. USA 116 (2019), https://doi.org/10.1073/pnas.1901259116,
  Materials and Methods, "Test for an Effect of Parental Age on the Male Mutation Bias".
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics.GLM.CountData
open scoped NNReal unitInterval

namespace Domains.Biology.StatisticalGenetics.PhasedDeNovoMutations

/-- **Joint law of a de novo mutation count and its phased part.** For a rate `λ` (`lam`) in
`ℝ≥0` and a phasing probability `p` in `[0, 1]`, the law of the pair `(X, Y)`, where `X ~ Po(λ)`
is the number of de novo mutations of one parental origin in a proband and `Y` is the number of
them that are phased (assigned to that parent), each mutation being phased independently with
probability `p`: given `X = n`, `Y ~ Bin(n, p)`, the law of the number of elements of a random
subset of `n` items that contains each item independently with probability `p`. It is the
composition `Po(λ) ⊗ₘ (n ↦ Bin(n, p))` of the Poisson law with the binomial kernel. Its image
under `(n, k) ↦ (k, n - k)`, the law of the phased and the unphased counts, is
`ProbabilityTheory.poissonBinomialSplit λ p`.

Source: the phasing model of Gao et al. (2019), Materials and Methods, "Test for an Effect of
Parental Age on the Male Mutation Bias". -/
noncomputable def phasingLaw (lam : ℝ≥0) (p : I) : Measure (ℕ × ℕ) :=
  (poissonMeasure lam).compProd (Kernel.ofFunOfCountable fun n => binomial n p)

-- `phasingLaw λ p` is a probability measure.
instance isProbabilityMeasure_phasingLaw (lam : ℝ≥0) (p : I) :
    IsProbabilityMeasure (phasingLaw lam p) := by
  have : IsMarkovKernel (Kernel.ofFunOfCountable fun n : ℕ => binomial n p) :=
    ⟨fun n => inferInstanceAs (IsProbabilityMeasure (binomial n p))⟩
  unfold phasingLaw
  infer_instance

-- The law of the phased and the unphased counts is Poisson count splitting.
theorem map_phasingLaw_eq_poissonBinomialSplit (lam : ℝ≥0) (p : I) :
    (phasingLaw lam p).map (fun nk : ℕ × ℕ => (nk.2, nk.1 - nk.2)) =
      poissonBinomialSplit lam p := rfl

-- The mass of `phasingLaw λ p` at `(n, k)` is `P(X = n) * P(Y = k | X = n)`.
theorem phasingLaw_singleton (lam : ℝ≥0) (p : I) (n k : ℕ) :
    phasingLaw lam p {(n, k)} = poissonMeasure lam {n} * binomial n p {k} := by
  have : IsMarkovKernel (Kernel.ofFunOfCountable fun n : ℕ => binomial n p) :=
    ⟨fun n => inferInstanceAs (IsProbabilityMeasure (binomial n p))⟩
  rw [phasingLaw, ← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton n) (measurableSet_singleton k),
    lintegral_singleton, mul_comm]
  rfl

/-- **Expected paternal share of de novo mutations.** For expected numbers `λ_P` and `λ_M`
(`lamP`, `lamM`) in `ℝ≥0` of paternal and maternal de novo mutations of a proband, the expected
share `r = λ_P / (λ_P + λ_M)` of its de novo mutations that are paternal, as an element of
`[0, 1]`. It is `0` when `λ_P + λ_M = 0`, by Lean's convention `x / 0 = 0`. It is defined as the
library fraction `libraryFraction λ_P λ_M` of the exact conditional Poisson test, which is the
same formula.

Source: Gao et al. (2019), Materials and Methods, "Test for an Effect of Parental Age on the Male
Mutation Bias" (`r_i`). -/
noncomputable def paternalShare (lamP lamM : ℝ≥0) : I :=
  libraryFraction lamP lamM

@[simp]
theorem coe_paternalShare (lamP lamM : ℝ≥0) :
    (paternalShare lamP lamM : ℝ) = lamP / (lamP + lamM) := rfl

-- The phased count of `phasingLaw λ p` has law `Po(p * λ)` (Poisson thinning): the first marginal
-- of Poisson count splitting, the law of the phased and the unphased counts.
theorem map_snd_phasingLaw (lam : ℝ≥0) (p : I) :
    (phasingLaw lam p).map Prod.snd = poissonMeasure (unitInterval.toNNReal p * lam) := by
  have h := congrArg (Measure.map Prod.fst) (poissonBinomialSplit_eq_prod lam p)
  rw [← map_phasingLaw_eq_poissonBinomialSplit,
    Measure.map_map measurable_fst (measurable_of_countable _), Measure.map_fst_prod, measure_univ,
    one_smul] at h
  exact h

/-- **Paternal fraction of phased de novo mutations** (Gao et al. 2019, Materials and Methods,
"Test for an Effect of Parental Age on the Male Mutation Bias"). Let `μ` be a measure on `Ω` and
let `X_P`, `Y_P`, `X_M`, `Y_M` (`XP`, `YP`, `XM`, `YM`) be `ℕ`-valued functions on `Ω` such that
the paternal pair `(X_P, Y_P)` and the maternal pair `(X_M, Y_M)` are independent under `μ`, with
laws `phasingLaw λ_P p` and `phasingLaw λ_M p` for rates `λ_P`, `λ_M` (`lamP`, `lamM`) in `ℝ≥0`
and a phasing probability `p` in `[0, 1]`. That is, the numbers `X_P ~ Po(λ_P)` and
`X_M ~ Po(λ_M)` of paternal and maternal de novo mutations are independent and, given them, the
phased paternal and maternal counts `Y_P` and `Y_M` are independent with laws `Bin(X_P, p)` and
`Bin(X_M, p)`: each mutation is phased independently with the same probability `p`, whatever its
origin. Let `Y_P` and `Y_M` be measurable. Then:

* `Y_P` and `Y_M` are independent, with laws `Po(p * λ_P)` and `Po(p * λ_M)`;
* for every `n : ℕ` with `μ(Y_P + Y_M = n) ≠ 0`, under `μ` conditioned on `Y_P + Y_M = n`, `Y_P`
  has law `Bin(n, r)`, where `r = paternalShare λ_P λ_M = λ_P / (λ_P + λ_M)` does not involve
  `p` (when `λ_P + λ_M = 0`, so that `r = 0`, both phased counts vanish almost surely, the only
  such `n` is `0`, and `Bin(0, r)` is the point mass at `0`);
* if `p > 0` and `λ_P + λ_M > 0`, then `μ(Y_P + Y_M = n) ≠ 0` for every `n : ℕ`.

The source states the model, the first item (by the thinning property of Poisson processes) and
the binomial law given the total; the conditions on `n` and the last item are added here. -/
theorem phased_counts_poisson_cond_binomial {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {XP YP XM YM : Ω → ℕ} {lamP lamM : ℝ≥0} {p : I}
    (hPlaw : HasLaw (fun ω => (XP ω, YP ω)) (phasingLaw lamP p) μ)
    (hMlaw : HasLaw (fun ω => (XM ω, YM ω)) (phasingLaw lamM p) μ)
    (hPM : IndepFun (fun ω => (XP ω, YP ω)) (fun ω => (XM ω, YM ω)) μ)
    (hYP : Measurable YP) (hYM : Measurable YM) :
    IndepFun YP YM μ ∧
      HasLaw YP (poissonMeasure (unitInterval.toNNReal p * lamP)) μ ∧
      HasLaw YM (poissonMeasure (unitInterval.toNNReal p * lamM)) μ ∧
      (∀ n : ℕ, μ {ω | YP ω + YM ω = n} ≠ 0 →
        HasLaw YP (binomial n (paternalShare lamP lamM)) (μ[|{ω | YP ω + YM ω = n}])) ∧
      (0 < p → 0 < lamP + lamM → ∀ n : ℕ, μ {ω | YP ω + YM ω = n} ≠ 0) := by
  have hind : IndepFun YP YM μ := hPM.comp measurable_snd measurable_snd
  have hlaw {X Y : Ω → ℕ} {lam : ℝ≥0} (h : HasLaw (fun ω => (X ω, Y ω)) (phasingLaw lam p) μ) :
      HasLaw Y (poissonMeasure (unitInterval.toNNReal p * lam)) μ := by
    have h' := (hasLaw_map (P := phasingLaw lam p) measurable_snd.aemeasurable).comp h
    rw [map_snd_phasingLaw] at h'
    exact h'
  have hYPlaw := hlaw hPlaw
  have hYMlaw := hlaw hMlaw
  -- The rates in the form `s * r` of the exact conditional test, with `r` the phasing probability.
  have hYPlaw' : HasLaw YP (poissonMeasure (lamP * unitInterval.toNNReal p)) μ := by
    rwa [mul_comm] at hYPlaw
  have hYMlaw' : HasLaw YM (poissonMeasure (lamM * unitInterval.toNNReal p)) μ := by
    rwa [mul_comm] at hYMlaw
  refine ⟨hind, hYPlaw, hYMlaw, fun n hn => ?_, fun hp hlam n => ?_⟩
  · rcases eq_or_ne (lamP + lamM) 0 with hlam | hlam
    · -- No mutation is expected: both phased counts are `Po(0)`, so the total is `0`. The exact
      -- test with library sizes `1, 1` and rate `0` still gives a binomial law given the total,
      -- and every binomial law with `0` trials is the point mass at `0`.
      have hP0 : lamP = 0 := le_antisymm (hlam ▸ le_self_add) bot_le
      have hM0 : lamM = 0 := le_antisymm (hlam ▸ le_add_self) bot_le
      have h1P : HasLaw YP (poissonMeasure (1 * 0)) μ := by simpa [hP0] using hYPlaw
      have h1M : HasLaw YM (poissonMeasure (1 * 0)) μ := by simpa [hM0] using hYMlaw
      have hcond := hasLaw_cond_binomial_libraryFraction (s₁ := 1) (s₂ := 1) (r := 0)
        (by norm_num) hYP hYM h1P h1M hind hn
      have hn0 : n = 0 := by
        by_contra hne
        apply hn
        have hsum := (hind.hasLaw_add_poissonMeasure h1P h1M).measure_eq (p := (· = n))
          (measurableSet_singleton n)
        refine hsum.trans ?_
        simp [poissonMeasure_singleton, hne]
      subst hn0
      rw [binomial_zero] at hcond ⊢
      exact hcond
    · exact hasLaw_cond_binomial_libraryFraction (pos_iff_ne_zero.2 hlam) hYP hYM hYPlaw'
        hYMlaw' hind hn
  · have hr : 0 < unitInterval.toNNReal p := by
      rw [← NNReal.coe_pos, unitInterval.coe_toNNReal]
      exact hp
    exact measure_add_eq_ne_zero hlam hr hYPlaw' hYMlaw' hind n

end Domains.Biology.StatisticalGenetics.PhasedDeNovoMutations
