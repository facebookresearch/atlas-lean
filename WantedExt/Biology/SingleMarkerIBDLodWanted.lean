/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.WithBot

/-! # Single-marker IBD1 LOD scores with independent allele errors -/

@[expose] public section

namespace WantedExt.Biology.SingleMarkerIBDLodWanted

open MathlibExt.Biology.PopulationGenetics.HardyWeinberg

/-- The three unordered genotypes `AA`, `AB` and `BB` at a diallelic marker with alleles A and B;
the two alleles within a genotype are unordered. -/
inductive Genotype
  | AA | AB | BB
  deriving DecidableEq

/-- **Genotype of an allele pair.** The unordered genotype of an ordered pair of alleles, where
`true` denotes allele A and `false` denotes allele B: `(true, true)` gives `AA`, `(false, false)`
gives `BB`, and a mixed pair gives `AB`. -/
def genotype (a : Bool × Bool) : Genotype :=
  match a with
  | (true, true) => .AA
  | (false, false) => .BB
  | _ => .AB

def exchangeAlleles : Genotype → Genotype
  | .AA => .BB
  | .AB => .AB
  | .BB => .AA

def genotypePair (a : (Bool × Bool) × (Bool × Bool)) : Genotype × Genotype :=
  (genotype a.1, genotype a.2)

noncomputable def frequency (p : PMF Bool) (a : Bool) : ℝ := (p a).toReal

/-- A true allele followed by an independent flip; `error true` is the error probability. -/
noncomputable def observedAlleles (p error : PMF Bool) : PMF Bool :=
  p.bind fun a => error.map fun flip => Bool.xor a flip

/-- Three independent ancestral alleles: the first is shared by the two individuals. -/
noncomputable def ibdAlleles (p : PMF Bool) : PMF ((Bool × Bool) × (Bool × Bool)) :=
  (offspring (iidGenotype p)).bind fun a => p.map fun b => ((a.1, a.2), (a.1, b))

/-- For alleles `a`, `b`, `c` and `d`, `ibdAlleles p` gives the first individual the ordered allele
pair `(a, b)` and the second `(c, d)` with probability `p a * p b * p d` when `a = c`, and `0`
otherwise. -/
theorem ibdAlleles_apply (p : PMF Bool) (a b c d : Bool) :
    ibdAlleles p ((a, b), (c, d)) =
      if a = c then p a * p b * p d else 0 := by
  simp only [ibdAlleles, PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type,
    Fintype.sum_bool, PMF.map_apply]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [offspring_apply, gamete_iidGenotype, mul_assoc]

noncomputable def errorFreeIBD (p : PMF Bool) : PMF (Genotype × Genotype) :=
  (ibdAlleles p).map genotypePair

/-- Four independent error indicators, including separate errors on the two shared copies. -/
noncomputable def observePair (error : PMF Bool)
    (a : (Bool × Bool) × (Bool × Bool)) : PMF ((Bool × Bool) × (Bool × Bool)) :=
  (iidGenotype (iidGenotype error)).map fun m =>
    ((Bool.xor a.1.1 m.1.1, Bool.xor a.1.2 m.1.2),
      (Bool.xor a.2.1 m.2.1, Bool.xor a.2.2 m.2.2))

noncomputable def observedIBD (p error : PMF Bool) : PMF (Genotype × Genotype) :=
  ((ibdAlleles p).bind (observePair error)).map genotypePair

/-- The unordered Hardy–Weinberg genotype law at the error-added allele frequencies. -/
noncomputable def observedGenotype (p error : PMF Bool) : PMF Genotype :=
  (offspring (iidGenotype (observedAlleles p error))).map genotype

noncomputable def nonIBD (p error : PMF Bool) : PMF (Genotype × Genotype) :=
  iidGenotype (observedGenotype p error)

noncomputable def ibdProbability (p error : PMF Bool) (g h : Genotype) : ℝ :=
  (observedIBD p error (g, h)).toReal

noncomputable def nonIBDProbability (p error : PMF Bool) (g h : Genotype) : ℝ :=
  (nonIBD p error (g, h)).toReal

def errorCount (m : (Bool × Bool) × (Bool × Bool)) : ℕ :=
  m.1.1.toNat + m.1.2.toNat + m.2.1.toNat + m.2.2.toNat

/-- `ε ^ j * (1 - ε) ^ (4 - j)`: the probability of one specified pattern of `j` allele errors among
the four observed alleles of a pair, each allele miscalled independently with probability `ε` (no
binomial coefficient). The exponent `4 - j` is natural-number subtraction, so for `j > 4` the value
is `ε ^ j`. -/
def patternWeight (ε : ℝ) (j : ℕ) : ℝ := ε ^ j * (1 - ε) ^ (4 - j)

/-- Each of the two allele calls may be missing. -/
abbrev AlleleCalls := Option Bool × Option Bool

def calledGenotype : AlleleCalls → Option Genotype
  | (some a, some b) => some (genotype (a, b))
  | _ => none

/-- For two individuals' allele calls `g` and `h` with all four calls present, the probability of
their observed genotype pair when they share one allele identical by descent, divided by its
probability when they share none, with alleles drawn from `p` and each miscalled independently with
law `error`; the ratio is `1` when any call is missing, and `0` when the denominator is `0`. -/
noncomputable def likelihoodRatio (p error : PMF Bool) (g h : AlleleCalls) : ℝ :=
  match calledGenotype g, calledGenotype h with
  | some x, some y => ibdProbability p error x y / nonIBDProbability p error x y
  | _, _ => 1

/-- Base-ten logarithm with a zero likelihood ratio represented by minus infinity. -/
noncomputable def logLikelihoodRatio (r : ℝ) : WithBot ℝ :=
  if r = 0 then ⊥ else (Real.logb 10 r : WithBot ℝ)

/-- For an allele law `p` with `a = p true`, `b = p false` (alleles A and B) and an error law
`error` with `ε = error true` and `e j = ε ^ j * (1 - ε) ^ (4 - j)`: `a + b = 1` and `0 ≤ ε ≤ 1`;
the error-added frequency of B is `f_B = (1 - ε) * b + ε * (1 - b) = b * (1 - 2 * ε) + ε`, so
`b = (f_B - ε) / (1 - 2 * ε)` when `1 - 2 * ε ≠ 0`; a pattern of `j` errors among a pair's four
observed alleles has probability `e j`; without errors, the IBD genotype-pair probabilities are
`a ^ 3` for (AA, AA), `a ^ 2 * b` for (AA, AB), `a * b` for (AB, AB), `0` for (AA, BB), `a * b ^ 2`
for (AB, BB) and `b ^ 3` for (BB, BB); with errors they are
`e 0 * a ^ 3 + 2 * e 1 * a ^ 2 * b + e 2 * a * b + 2 * e 3 * a * b ^ 2 + e 4 * b ^ 3` for (AA, AA),
`e 0 * a ^ 2 * b + (e 1 + 3 * e 2) * a * b + 2 * e 1 * a ^ 3 + e 3 * (a * b + 2 * b ^ 3) + e 4 * a *
b ^ 2` for (AA, AB), `(e 1 + e 2 + e 3) * a * b + e 2 * (a ^ 3 + b ^ 3)` for (AA, BB) and
`(e 0 + 4 * e 1 + 2 * e 2 + 4 * e 3 + e 4) * a * b + 4 * e 2 * (a ^ 3 + b ^ 3)` for (AB, AB), and
they are unchanged when the two individuals are swapped, or when the allele labels are exchanged in
both genotypes and in `p`; the observed genotype probabilities are `f_A ^ 2`, `2 * f_A * f_B` and
`f_B ^ 2`, and a pair's non-IBD probability is the product of its two genotype probabilities. -/
structure ModelIdentities (p error : PMF Bool) : Prop where
  frequencies_sum : frequency p true + frequency p false = 1
  error_bounds : 0 ≤ frequency error true ∧ frequency error true ≤ 1
  frequency_correction :
    frequency (observedAlleles p error) false =
      (1 - frequency error true) * frequency p false +
        frequency error true * (1 - frequency p false)
  frequency_affine :
    frequency (observedAlleles p error) false =
      frequency p false * (1 - 2 * frequency error true) + frequency error true
  frequency_inverse : 1 - 2 * frequency error true ≠ 0 →
    frequency p false =
      (frequency (observedAlleles p error) false - frequency error true) /
        (1 - 2 * frequency error true)
  error_pattern : ∀ m : (Bool × Bool) × (Bool × Bool),
    (iidGenotype (iidGenotype error) m).toReal =
      patternWeight (frequency error true) (errorCount m)
  true_AAAA : (errorFreeIBD p (.AA, .AA)).toReal = frequency p true ^ 3
  true_AAAB : (errorFreeIBD p (.AA, .AB)).toReal =
    frequency p true ^ 2 * frequency p false
  true_ABAB : (errorFreeIBD p (.AB, .AB)).toReal = frequency p true * frequency p false
  true_AABB : (errorFreeIBD p (.AA, .BB)).toReal = 0
  true_ABBB : (errorFreeIBD p (.AB, .BB)).toReal =
    frequency p true * frequency p false ^ 2
  true_BBBB : (errorFreeIBD p (.BB, .BB)).toReal = frequency p false ^ 3
  observed_AAAA :
    let a := frequency p true
    let b := frequency p false
    let e := patternWeight (frequency error true)
    ibdProbability p error .AA .AA =
      e 0 * a ^ 3 + 2 * e 1 * a ^ 2 * b + e 2 * a * b +
        (2 * e 3 * a * b ^ 2 + e 4 * b ^ 3)
  observed_AAAB :
    let a := frequency p true
    let b := frequency p false
    let e := patternWeight (frequency error true)
    ibdProbability p error .AA .AB =
      e 0 * a ^ 2 * b + (e 1 + 3 * e 2) * a * b + 2 * e 1 * a ^ 3 +
        (e 3 * (a * b + 2 * b ^ 3) + e 4 * a * b ^ 2)
  observed_AABB :
    let a := frequency p true
    let b := frequency p false
    let e := patternWeight (frequency error true)
    ibdProbability p error .AA .BB =
      (e 1 + e 2 + e 3) * a * b + e 2 * (a ^ 3 + b ^ 3)
  observed_ABAB :
    let a := frequency p true
    let b := frequency p false
    let e := patternWeight (frequency error true)
    ibdProbability p error .AB .AB =
      (e 0 + 4 * e 1 + 2 * e 2) * a * b + 4 * e 2 * (a ^ 3 + b ^ 3) +
        ((4 * e 3 + e 4) * a * b)
  allele_symmetry : ∀ g h : Genotype,
    ibdProbability (p.map Bool.not) error (exchangeAlleles g) (exchangeAlleles h) =
      ibdProbability p error g h
  individual_symmetry : ∀ g h : Genotype,
    ibdProbability p error h g = ibdProbability p error g h
  nonIBD_AA : (observedGenotype p error .AA).toReal =
    frequency (observedAlleles p error) true ^ 2
  nonIBD_AB : (observedGenotype p error .AB).toReal =
    2 * frequency (observedAlleles p error) true * frequency (observedAlleles p error) false
  nonIBD_BB : (observedGenotype p error .BB).toReal =
    frequency (observedAlleles p error) false ^ 2
  nonIBD_product : ∀ g h : Genotype,
    nonIBDProbability p error g h =
      (observedGenotype p error g).toReal * (observedGenotype p error h).toReal

abbrev Score := PMF Bool → PMF Bool → AlleleCalls → AlleleCalls → WithBot ℝ

/-- A score `lod` satisfies these identities when, for every allele law `p`, error law `error` and
allele calls `g` and `h`: the score is `0` if any call is missing; if both genotypes are called and
their IBD and non-IBD probabilities are both positive, it is the base-ten logarithm of their ratio;
if the IBD probability is `0` and the non-IBD probability is positive, it is minus infinity; and for
finitely many markers whose called genotype pairs all have positive non-IBD probability, the sum of
the scores is the base-ten logarithm of the product of the markers' likelihood ratios, or minus
infinity when that product is `0`. A zero non-IBD probability leaves the score unspecified. -/
structure ScoreIdentities (lod : Score) : Prop where
  missing : ∀ (p error : PMF Bool) (g h : AlleleCalls),
    calledGenotype g = none ∨ calledGenotype h = none → lod p error g h = 0
  complete : ∀ (p error : PMF Bool) (g h : AlleleCalls) (x y : Genotype),
    calledGenotype g = some x → calledGenotype h = some y →
    0 < ibdProbability p error x y → 0 < nonIBDProbability p error x y →
    lod p error g h =
      (Real.logb 10 (ibdProbability p error x y / nonIBDProbability p error x y) : WithBot ℝ)
  zero_numerator : ∀ (p error : PMF Bool) (g h : AlleleCalls) (x y : Genotype),
    calledGenotype g = some x → calledGenotype h = some y →
    ibdProbability p error x y = 0 → 0 < nonIBDProbability p error x y →
    lod p error g h = ⊥
  sum_eq_log_product : ∀ (n : ℕ) (p error : Fin n → PMF Bool)
      (g h : Fin n → AlleleCalls),
    (∀ (i : Fin n) (x y : Genotype),
      calledGenotype (g i) = some x → calledGenotype (h i) = some y →
      0 < nonIBDProbability (p i) (error i) x y) →
    (∑ i, lod (p i) (error i) (g i) (h i)) =
      logLikelihoodRatio (∏ i, likelihoodRatio (p i) (error i) (g i) (h i))

/-- The single-marker IBD1 LOD score under independent biallelic allele errors, together with
its probability identities. Each allele law is a probability mass function, so frequencies
sum to one and the error probability lies in [0, 1]. The IBD model samples one shared and two
unshared ancestral alleles; the non-IBD model samples four independent observed alleles.
Both models use the supplied Hardy–Weinberg offspring law. AB combines both allele orientations.

The three approximate displayed IBD probabilities are stated as exact identities with the
omitted three- and four-error contributions in the final parentheses. Dropping those
contributions gives the source's approximations; no small-error hypothesis is imposed. The
AA/BB identity is exact. Allele exchange supplies the remaining cases. The frequency inverse
is asserted only when its denominator is nonzero. Complete calls with positive likelihoods
have the base-10 log likelihood ratio; a zero IBD likelihood and positive null likelihood
has score minus infinity. Scores on zero null likelihood events are unspecified. Any missing
allele gives zero. With positive null likelihoods for complete calls, adding marker scores takes
the extended log of the product of their likelihood ratios, with marker-specific allele and
error laws.
Missing markers contribute a neutral likelihood ratio of one.

Thresholding maximal intervals, linear segment scanning, and thinning markers to approximate
linkage equilibrium are applications of these scores. The product has a joint-likelihood
interpretation when marker data
are independent under both models.

Source: B. L. Browning and S. R. Browning, "Detecting identity by descent and estimating genotype
error rates in sequence data", The American Journal of Human Genetics 93 (2013), 840–851,
Material and Methods ("IBD LOD Score", "Analysis Allele Error Rate"), Table 1 and Appendix A,
https://doi.org/10.1016/j.ajhg.2013.09.014. -/
public theorem_wanted singleMarkerIBDLod_specification :
    (∀ p error : PMF Bool, ModelIdentities p error) ∧
      ∃ lod : Score, ScoreIdentities lod

end WantedExt.Biology.SingleMarkerIBDLodWanted
