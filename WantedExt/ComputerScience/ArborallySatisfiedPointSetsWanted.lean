/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.ComputerScience.BinarySearchTreePointSetsWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- The two predicates and their exact characterizations in the real plane. -/
structure ArborallySatisfiedPointSetDefinitions where
  /-- Arboral satisfaction of a finite set of real points. -/
  arborallySatisfied : Finset (ℝ × ℝ) → Prop
  /-- Every pair differing in both coordinates has a third point in its closed rectangle. -/
  arborallySatisfied_iff (Y : Finset (ℝ × ℝ)) :
    arborallySatisfied Y ↔
      ∀ p ∈ Y, ∀ q ∈ Y, p.1 ≠ q.1 → p.2 ≠ q.2 →
        ∃ r ∈ Y, r ≠ p ∧ r ≠ q ∧
          r.1 ∈ Set.uIcc p.1 q.1 ∧ r.2 ∈ Set.uIcc p.2 q.2
  /-- Arborally satisfied supersets of an access sequence. -/
  arborallySatisfiedSuperset : {n : ℕ} → List (Fin n) → Finset (ℝ × ℝ) → Prop
  /-- Supersets contain the access points and use only the discrete key and time ranges. -/
  arborallySatisfiedSuperset_iff {n : ℕ} (requests : List (Fin n))
      (Y : Finset (ℝ × ℝ)) :
    arborallySatisfiedSuperset requests Y ↔
      arborallySatisfied Y ∧
        (∀ p ∈ pointSet requests, ((p.1 : ℝ), (p.2 : ℝ)) ∈ Y) ∧
        (∀ p ∈ Y, ∃ key : Fin n, p.1 = (key.val : ℝ) + 1) ∧
        (∀ p ∈ Y, ∃ time : Fin requests.length, p.2 = (time.val : ℝ) + 1)

/-- **Arborally satisfied point sets.** A finite set `Y ⊆ ℝ²` is arborally satisfied
exactly when every pair of its points differing in both coordinates has a point of
`Y` distinct from both endpoints in their closed axis-parallel rectangle.
An arborally satisfied superset of an access sequence `X` on `n` keys is such a set
containing `pointSet X`, embedded from the integer plane into the real plane, whose
key coordinates belong to `{1, …, n}` and time coordinates to `{1, …, X.length}`.
The discrete ranges use the same one-based indexing as `pointSet`; the general
arboral-satisfaction predicate allows arbitrary real coordinates. Finiteness is
represented by `Finset` in both predicates.

Source: Erik D. Demaine, Dion Harmon, John Iacono, Daniel Kane and Mihai Pătraşcu,
"The Geometry of Binary Search Trees", SODA (2009).
-/
def_wanted arborallySatisfiedPointSets : ArborallySatisfiedPointSetDefinitions

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
