/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Immunology.HLAReadLikelihood
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Q93 fallback and a likelihood-share second pass for HLA allele typing

Statements over the proved read-likelihood model `Domains.Biology.Immunology.HLAReadLikelihood`
that it does not yet contain: the unaligned-pair fallback is the least probability of any base
calls at quality 93, and a second pass that weights shared pairs by their share of the pair
likelihood. -/

@[expose] public section

open scoped NNReal
open Domains.Biology.Immunology.HLAReadLikelihood

namespace WantedExt.Biology.HLAReadLikelihoodWanted

variable {A : Type*}

/-- The sum of the natural logarithms of the two end likelihoods of a read pair at the reference
bases of its alignment to candidate `a`, and zero when the pair does not align to `a`.

Source: Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
noncomputable def baseLog (r : ReadPair A) (a : A) : ℝ :=
  match r.alignment a with
  | some (x, y) => Real.log (r.left.likelihood x) + Real.log (r.right.likelihood y)
  | none => 0

/-- The weight of a read pair in the second pass for candidate `a` after the first allele `w`:
the share `l_a / (l_a + l_w)` of the candidate's pair likelihood `l_a` when the pair aligns to
both `a` and `w`, and `1` otherwise. Main's `secondWeight` instead uses shares of centered
sequence log gains, as in the POLYSOLVER v1.0 script.

Source: Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
noncomputable def likelihoodShareWeight (run : List ℕ) (r : ReadPair A) (w a : A) : ℝ :=
  if (r.alignment a).isSome && (r.alignment w).isSome then
    pairLikelihood run r a / (pairLikelihood run r a + pairLikelihood run r w)
  else 1

/-- The second-pass score of candidate `a` after the first allele `w`: the log prior of `a`,
plus, over the read pairs, the weighted `baseLog` and the log insert frequency of each pair
aligned to `a`, and the log Q93 fallback `unalignedPenalty` of each pair that does not align.
Only the base-quality log term is weighted.

Source: Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
noncomputable def shareLogScore (prior : A → ℝ) (run : List ℕ) (reads : List (ReadPair A))
    (w a : A) : ℝ :=
  Real.log (prior a) + (reads.map fun r =>
    if (r.alignment a).isSome then
      likelihoodShareWeight run r w a * baseLog r a + Real.log (insertFrequency run r.insertSize)
    else Real.log (unalignedPenalty r.left.length r.right.length)).sum

/-- **Q93 fallback and likelihood-share second pass for HLA allele typing.** For ends of lengths
`n` and `m` and any reference bases, the fallback `unalignedPenalty n m = (10^(-9.3)/3)^(n+m)`
is the least probability that `emission` at quality 93 gives to any base calls on both ends.
For a nonempty finite panel of candidates, positive priors and positive pair likelihoods, a
first allele `w` maximizes the posterior; every likelihood-share weight lies in `[0, 1]`; and a
second allele maximizes `shareLogScore` after `w`. Ties are allowed, and the two alleles need
not be distinct.

Source: S. A. Shukla, M. S. Rooney, M. Rajasagi, G. Tiao, P. M. Dixon, M. S. Lawrence et al.,
"Comprehensive analysis of cancer-associated somatic mutations in class I HLA genes",
Nature Biotechnology (2015), Online Methods, "Allele inference",
https://doi.org/10.1038/nbt.3344. -/
public theorem_wanted readLikelihood_fallback_and_share_second_pass :
    (∀ (n m : ℕ) (x : Fin n → Fin 4) (y : Fin m → Fin 4),
      IsLeast (Set.range fun b : (Fin n → Fin 4) × (Fin m → Fin 4) =>
        (∏ i, emission 93 (x i) (b.1 i)) * ∏ j, emission 93 (y j) (b.2 j))
        (unalignedPenalty n m)) ∧
    ∀ [Fintype A] [Nonempty A] (prior : A → ℝ) (run : List ℕ) (reads : List (ReadPair A)),
      (∀ a, 0 < prior a) → (∀ a, ∀ r ∈ reads, 0 < pairLikelihood run r a) →
      ∃ w : A, IsMaxOn (posterior prior run reads) Set.univ w ∧
        (∀ a, ∀ r ∈ reads, likelihoodShareWeight run r w a ∈ Set.Icc 0 1) ∧
        ∃ v : A, IsMaxOn (shareLogScore prior run reads w) Set.univ v

end WantedExt.Biology.HLAReadLikelihoodWanted
