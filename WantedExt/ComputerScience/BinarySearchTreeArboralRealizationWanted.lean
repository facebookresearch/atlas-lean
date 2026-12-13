/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.AccessModel
public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.ArborallySatisfied
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import WantedExt.ComputerScience.BinarySearchTreePointSetsWanted
import all WantedExt.ComputerScience.BinarySearchTreePointSetsWanted

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- **Arborally satisfied supersets are realized by offline BST executions.**
For requests `X = (x₁, …, xₘ)` on `n > 0` keys, every arborally satisfied superset `Y`
of `X` is realized by an offline binary search tree execution on `X`: from a suitable
initial strict tree, some plan serves `X` with per-access touched sets `Tₜ` touching
exactly the keys of `Y` at each time, and the touched-node cost `∑ₜ |Tₜ|` equals `|Y|`.
The plan may depend on the entire request sequence. Keys and times are one-based as in
`IsArborallySatisfiedSuperset`. The hypothesis `0 < n` is supplied from the source: with
no keys, `Tree 0` is empty while the empty set is a satisfied superset of the empty sequence.

Source: Erik D. Demaine, Dion Harmon, John Iacono, Daniel Kane and Mihai Pătraşcu,
"The Geometry of Binary Search Trees", SODA (2009).
-/
theorem_wanted arborallySatisfiedSuperset_realized {n : ℕ} (requests : List (Fin n))
    (Y : Finset (ℝ × ℝ)) (hn : 0 < n) (hY : IsArborallySatisfiedSuperset requests Y) :
    ∃ (start finish : Tree n) (plan : List (List Primitive)) (operationCost : ℕ)
      (touches : List (Finset (Fin n))),
      Serves start requests plan finish operationCost ∧
      TouchTrace start requests plan finish touches ∧
      touches.length = requests.length ∧
      (∀ (i : Fin touches.length) (key : Fin n),
        key ∈ touches[i] ↔ ((key.val : ℝ) + 1, (i.val : ℝ) + 1) ∈ Y) ∧
      (touches.map Finset.card).sum = Y.card

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
