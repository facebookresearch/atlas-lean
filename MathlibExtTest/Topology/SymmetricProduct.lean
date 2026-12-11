/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.SymmetricProduct
import Mathlib.Tactic

open Topology.SymmetricProduct
open scoped Topology.SymmetricProduct

-- A quotient test not requiring the source to be Hausdorff: addition on unordered pairs of
-- elements of a topological abelian group is continuous, including on the diagonal.
example {G : Type*} [AddCommGroup G] [TopologicalSpace G] [ContinuousAdd G] :
    Continuous (fun s : Sym G 2 ↦ s.val.sum) := by
  apply (isQuotientMap_unordered 2).continuous_iff.mpr
  change Continuous (fun v : Fin 2 → G ↦ (Finset.univ.val.map v).sum)
  exact continuous_finsetSum _ fun i _ ↦ continuous_apply i

-- Permuting coordinates loses the order, but padding a pair with a repeated entry adds a
-- further copy. This checks the actual tuple map rather than only cardinality of the space.
example {X : Type*} [TopologicalSpace X] (x y : X) :
    unordered ![x, y] = unordered ![y, x] ∧
    (addPoint x 2 (unordered ![x, y])).val = {x, x, y} := by
  constructor
  · apply Sym.ext; simp [unordered, List.ofFn_succ]; exact List.Perm.swap _ _ []
  · change x ::ₘ (Finset.univ.val.map ![x, y]) = _
    rw [Fin.univ_val_map]; rfl
