/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.DetectionPower
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Order.Interval.Set.OrdConnected

/-! # Binomial scan for recombination on a phylogenetic branch -/

@[expose] public section

namespace WantedExt.Biology.BinomialRecombinationScanWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.CancerGenomics.DetectionPower
open scoped unitInterval

/-- A window in called-position order, centered at `c` in the interior and shifted at
alignment ends to retain its length. For an unshifted window of even length, `w / 2`
positions lie to the left of `c`.
Its interpretation as a length-`w` window requires `0 < w` and `w ≤ g`. -/
def centeredWindow (g w : ℕ) (c : Fin g) : Finset (Fin g) :=
  Finset.univ.filter fun j =>
    min (c.val - w / 2) (g - w) ≤ j.val ∧
      j.val < min (c.val - w / 2) (g - w) + w

/-- Number of point mutations in the called positions of a window under the null model. -/
def windowCount {Ω : Type*} (g : ℕ) (X : Fin g → Ω → ℕ)
    (W : Finset (Fin g)) (ω : Ω) : ℕ :=
  ∑ j ∈ W, X j ω

/-- Fix a branch of a rooted phylogeny with `sB` reconstructed base substitutions and `g`
called, nonmissing positions on its descendant node. `Fin g` indexes only those called
positions, in genomic order; `substitutions` records their observed substitution sites.
The uniform point-mutation null is modeled by independent Bernoulli trials at these positions
with density `p = sB / g` (a one-trial binomial law). This is the binomial null used for the
scan, with the observed density fixed, rather than conditioning the null trials on their total.

For any chosen length `100 ≤ w ≤ 10000`, `w ≤ g`, and `w * p ≥ 10`, each length-`w` window
has binomial count law. Scan one centered window per observed substitution. Its observed count
`sw` has upper-tail probability equal to the inclusive binomial sum, and it is significant
exactly when that probability is strictly below `0.05 / sB`. Candidate recombination blocks
are the maximal nonempty contiguous subsets of the union of significant windows. Thus
overlapping or adjacent significant windows belong to the same block.

Positive `g` and `sB` make both denominators meaningful; `p : unitInterval` gives the
probability domain. Window lengths are supplied only when admissible. The centering convention
shifts windows at alignment ends and puts `w / 2` positions to the left in the interior.
No independence of overlapping window counts is required.

The paper specifies the sliding-window binomial model and threshold. It does not prove the
statement for arbitrary sets of `w` positions or prescribe the endpoint and even-width
conventions used here.

Source: N. J. Croucher et al., "Rapid phylogenetic analysis of large samples of recombinant
bacterial whole genome sequences using Gubbins", Nucleic Acids Research 43(3) (2015), e15,
Materials and Methods, "Description of algorithm", https://doi.org/10.1093/nar/gku1196. -/
public theorem_wanted binomialScan_specification
    (g sB w : ℕ) (hg : 0 < g) (hsB : 0 < sB)
    (substitutions : Finset (Fin g)) (hsubstitutions : substitutions.card = sB)
    (p : unitInterval) (hdensity : (p : ℝ) = (sB : ℝ) / (g : ℝ))
    (hwMin : 100 ≤ w) (hwMax : w ≤ 10000) (hwGenome : w ≤ g)
    (hwExpected : 10 ≤ (w : ℝ) * (p : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin g → Ω → ℕ) (hIndependent : iIndepFun X μ)
    (hPointMutation : ∀ j, HasLaw (X j) (binomial 1 p) μ) :
    (∀ W : Finset (Fin g), W.card = w →
      HasLaw (windowCount g X W) (binomial w p) μ) ∧
    (Fintype.card {c : Fin g // c ∈ substitutions} = sB) ∧
    (∀ c : {c : Fin g // c ∈ substitutions},
      (centeredWindow g w c.val).card = w ∧ c.val ∈ centeredWindow g w c.val) ∧
    ∃ significant : Set {c : Fin g // c ∈ substitutions},
      ∃ blocks : Set (Set (Fin g)),
        (∀ c : {c : Fin g // c ∈ substitutions},
          let W := centeredWindow g w c.val
          let sw := (substitutions ∩ W).card
          μ.real {ω | sw ≤ windowCount g X W ω} = upperTail w (p : ℝ) sw ∧
          upperTail w (p : ℝ) sw =
            ∑ i ∈ Finset.Ico sw (w + 1),
              (w.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (w - i) ∧
          (c ∈ significant ↔
            μ.real {ω | sw ≤ windowCount g X W ω} < (0.05 : ℝ) / (sB : ℝ))) ∧
        (let covered : Set (Fin g) :=
          {j | ∃ c : {c : Fin g // c ∈ substitutions},
            c ∈ significant ∧ j ∈ centeredWindow g w c.val}
        ∀ C : Set (Fin g), C ∈ blocks ↔
          C.Nonempty ∧ C.OrdConnected ∧ C ⊆ covered ∧
          ∀ D : Set (Fin g),
            D.Nonempty → D.OrdConnected → D ⊆ covered → C ⊆ D → D = C)

end WantedExt.Biology.BinomialRecombinationScanWanted
