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
public import WantedExt.ComputerScience.BinarySearchTreePointSetsWanted
public import Mathlib.Data.Finset.Image
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- **Touched set of a BST execution is an arborally satisfied superset.**
For requests `X` on `n > 0` keys, every execution in `Serves` with touch trace
`touches` has its integer touched set `touchedSet touches`, embedded into `ℝ × ℝ`
by casting each coordinate, as an arborally satisfied superset of `X`: the embedded
set is arborally satisfied, contains the points of `X`, and has key coordinates in
`{1, …, n}` and time coordinates in `{1, …, X.length}`. Keys and times are one-based;
`Tree n` supplies `n > 0`.

Source: Erik D. Demaine, Dion Harmon, John Iacono, Daniel Kane and Mihai Pătraşcu,
"The Geometry of Binary Search Trees", SODA (2009).
-/
theorem_wanted touchedSet_isArborallySatisfiedSuperset {n : ℕ} (start finish : Tree n)
    (requests : List (Fin n)) (plan : List (List Primitive)) (operationCost : ℕ)
    (touches : List (Finset (Fin n)))
    (hserves : Serves start requests plan finish operationCost)
    (htrace : TouchTrace start requests plan finish touches) :
    IsArborallySatisfiedSuperset requests
      ((touchedSet touches).image fun p => ((p.1 : ℝ), (p.2 : ℝ)))

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
