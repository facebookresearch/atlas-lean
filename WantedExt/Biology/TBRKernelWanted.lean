/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted
public import CSLibExt.Complexity.NPComplete.TBRDistanceDefs

/-!
# A `9k - 8` leaf kernel for TBR distance
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted

open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open MetaMathlibExt.ComplexityTheory
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

/-- For phylogenetic trees `T`, `T′` on `m` taxa and a parameter `k`, the output
`(decided, answer, m₁, T₁, T₁′, k₁)` is correct if either `decided` holds and `answer` is true
exactly when `d_TBR(T, T′) ≤ k`, or `decided` does not hold, `T₁` and `T₁′` are unrooted binary
phylogenetic trees on `m₁` taxa, `k₁ ≤ k`, `d_TBR(T, T′) ≤ k` exactly when
`d_TBR(T₁, T₁′) ≤ k₁`, and `m₁ ≤ 9k − 8`, with subtraction truncated at zero. Unused components
impose no conditions. -/
def KernelOutputCorrect {m : ℕ} {T T' : TreeData}
    (hT : IsPhyloTree m T) (hT' : IsPhyloTree m T') (k : ℕ)
    (output : Bool × Bool × TBRDistanceInstance) : Prop :=
  let (decided, answer, m₁, T₁, T₁', k₁) := output
  if decided then
    answer = true ↔ tbrDist (toTree hT) (toTree hT') ≤ k
  else
    ∃ (hT₁ : IsPhyloTree m₁ T₁) (hT₁' : IsPhyloTree m₁ T₁'),
      k₁ ≤ k ∧
      (tbrDist (toTree hT) (toTree hT') ≤ k ↔
        tbrDist (toTree hT₁) (toTree hT₁') ≤ k₁) ∧
      m₁ ≤ 9 * k - 8

/-- **A `9k - 8` leaf kernel for TBR distance.** One polynomial-time algorithm, given two
unrooted binary phylogenetic trees on a common finite leaf set and `k ≥ 2`, either correctly
decides whether their TBR distance is at most `k`, or returns two such trees on a common new
leaf set and a parameter `k₁ ≤ k`, preserving the decision answer with at most `9 * k - 8`
leaves. The leaf bound uses the original parameter.

Finite leaf sets are numbered as `Fin m`; trees use the existing `TreeData` representation.
Polynomial time is measured in the canonical bitstring encodings of the input and tagged
output. Parameters are nonnegative integers represented by naturals; for `k ≥ 2`, natural
subtraction in `9 * k - 8` agrees with integer subtraction. No lower bound of two is imposed
on the output parameter or on either leaf count.

Source: Steven Kelk, Simone Linz and Ruben Meuwese, "Deep kernelization for the Tree
Bisection and Reconnection (TBR) distance in phylogenetics", Journal of Computer and System
Sciences 142 (2024), 103519, https://doi.org/10.1016/j.jcss.2024.103519;
Theorem 6, Section 4, in the numbering of arXiv:2206.04451. -/
public theorem_wanted tbr_kernelization :
    ∃ algorithm : TBRDistanceInstance → Bool × Bool × TBRDistanceInstance,
      IsPolyTime algorithm ∧
      ∀ (m : ℕ) (T T' : TreeData) (k : ℕ)
        (hT : IsPhyloTree m T) (hT' : IsPhyloTree m T'),
        2 ≤ k → KernelOutputCorrect hT hT' k (algorithm (m, T, T', k))

end WantedExt.Biology.TBRKernelWanted
