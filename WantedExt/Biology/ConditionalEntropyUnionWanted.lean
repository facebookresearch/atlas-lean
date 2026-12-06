/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.SegmentationEntropy

/-! # Conditional entropy of segmentations via their union -/

@[expose] public section

namespace WantedExt.Biology.ConditionalEntropyUnionWanted

open Composition.Segmentation

/-- For segmentations `P` and `Q` of the same nonempty sequence of `n` positions,
let `U = refinement P Q` have precisely the union of their boundary sets.
The conditional entropy of the `P` block given the `Q` block, both observed at
one uniformly sampled position, is `H(U) - H(Q)`. Entropies are in bits
(base-2 logarithms); block probabilities are their lengths divided by `n`.

Source: N. Haiminen, H. Mannila and E. Terzi, "Comparing segmentations by applying
randomization techniques", BMC Bioinformatics 8:171 (2007), Methods, Lemma 1,
https://doi.org/10.1186/1471-2105-8-171. -/
public theorem_wanted conditional_eq_entropy_union_sub (n : ℕ) [NeZero n]
    (P Q : Composition n) :
    conditional P Q = entropy (refinement P Q) - entropy Q

end WantedExt.Biology.ConditionalEntropyUnionWanted
