/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.MultiTreeAgreementForest

/-!
# Tests for the agreement forests of several trees

Witnesses for the declarations of `Domains.Biology.ComputationalBiology.MultiTreeAgreementForest`:

* the chain length `r = min {max {k, 3}, t + 1}` and the bounds on the number of taxa for small
  parameters, and the bound `15 k - 24` for two trees;
* the partition into single taxa is an agreement forest of every family of unrooted trees and of
  rooted trees, with as many blocks as taxa;
* reversing a chain.
-/

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open MetaMathlibExt.Complexity.NPComplete.TBRDistance (spanVerts)
open Domains.Biology.ComputationalBiology.MultiTreeAgreementForest

namespace DomainsTest.Biology.ComputationalBiology.MultiTreeAgreementForest

example : chainLength 2 2 = 3 := by norm_num [chainLength]

example : chainLength 10 2 = 3 := by norm_num [chainLength]

example : chainLength 10 20 = 10 := by norm_num [chainLength]

example : chainLength 1 20 = 3 := by norm_num [chainLength]

/-- Two trees, target `2`: `r = 3` and at most `4·2·3·2 - 4·2·3 - 3·3·2 = 6` taxa. -/
example : unrootedKernelBound 2 2 = 6 := by norm_num [unrootedKernelBound, chainLength]

/-- Two rooted trees, target `2`: `r = 3` and at most `(2·2·3 + 1)(2 - 1) - 3 = 10` taxa. -/
example : rootedKernelBound 2 2 = 10 := by norm_num [rootedKernelBound, chainLength]

/-- Three trees, target `4`: `r = min {4, 4} = 4`. -/
example : chainLength 4 3 = 4 := by norm_num [chainLength]

example (k : ℕ) (hk : 3 ≤ k) : unrootedKernelBound k 2 = 15 * k - 24 :=
  unrootedKernelBound_two hk

example (k : ℕ) (hk : 3 ≤ k) : rootedKernelBound k 2 = 13 * k - 16 :=
  rootedKernelBound_two hk

/-- The partition of four taxa into single taxa is an agreement forest of two copies of any
unrooted tree, with four blocks. -/
example (T : UnrootedBinaryTree (Fin 4)) :
    IsAgreementForestOf (fun _ : Fin 2 => T) (⊥ : Finpartition (Finset.univ : Finset (Fin 4))) ∧
      (⊥ : Finpartition (Finset.univ : Finset (Fin 4))).parts.card = 4 :=
  ⟨isAgreementForestOf_bot _, by simp⟩

/-- The same for rooted trees: the four taxa other than the root `0` of five labels. -/
example (T : UnrootedBinaryTree (Fin 5)) :
    IsRootedAgreementForestOf 0 (fun _ : Fin 2 => T)
        (⊥ : Finpartition (Finset.univ.erase (0 : Fin 5))) ∧
      (⊥ : Finpartition (Finset.univ.erase (0 : Fin 5))).parts.card = 4 :=
  ⟨isRootedAgreementForestOf_bot _ _, by simp⟩

/-- The subtree spanned by one taxon is its leaf. -/
example (T : UnrootedBinaryTree (Fin 4)) : spanVerts T {2} = {(T.label 2 : T.V)} :=
  spanVerts_singleton T 2

example (T : UnrootedBinaryTree (Fin 4)) (x : Fin 3 → Fin 4) (h : IsChain T x) :
    IsChain T (x ∘ Fin.rev) :=
  h.rev

end DomainsTest.Biology.ComputationalBiology.MultiTreeAgreementForest
