/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Tree.LeafChain
import MathlibExt.Combinatorics.Tree.SplitAgreement

@[expose] public section

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.UnrootedBinaryTree SplitAgreement

example (G : SimpleGraph Bool) (huv : G.Adj false true) :
    ([false, false, true, true].destutter (· ≠ ·)).IsChain G.Adj := by
  apply isChain_destutter_adj
  simp [huv]

example : ¬ ([false, true, false, true].destutter (· ≠ ·)).Nodup := by decide

example : ([false, false, true, true].destutter (· ≠ ·)).Nodup := by decide

example : ¬ FeasibleOn (fun _ : Unit => ({∅} : Finset (Finset Bool))) {false} 0 := by
  rintro ⟨c, -⟩
  exact Fin.elim0 (c ⟨false, by decide⟩)

example : FeasibleOn (fun _ : Unit => ({∅} : Finset (Finset Bool))) ∅ 0 := by
  refine ⟨fun x => (Finset.notMem_empty x.val x.property).elim, fun _ _ b => Fin.elim0 b,
    fun _ b => Fin.elim0 b⟩

end
