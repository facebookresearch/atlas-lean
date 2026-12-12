/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# Arborally satisfied point sets

Arboral satisfaction of a finite set of points of the real plane, and arborally satisfied
supersets of an access sequence, with one-based key and time coordinates.

Source: Erik D. Demaine, Dion Harmon, John Iacono, Daniel Kane and Mihai Pătraşcu,
"The Geometry of Binary Search Trees", SODA (2009).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- **Arborally satisfied point set.** A finite set `Y ⊆ ℝ²` is arborally satisfied when every
two of its points that differ in both coordinates have a point of `Y`, distinct from both, in
their closed axis-parallel rectangle. -/
def IsArborallySatisfied (Y : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Y, ∀ q ∈ Y, p.1 ≠ q.1 → p.2 ≠ q.2 →
    ∃ r ∈ Y, r ≠ p ∧ r ≠ q ∧ r.1 ∈ Set.uIcc p.1 q.1 ∧ r.2 ∈ Set.uIcc p.2 q.2

/-- **Arborally satisfied superset of an access sequence.** For an access sequence `requests`
on `n` keys, a finite set `Y ⊆ ℝ²` that is arborally satisfied, contains the points
`(requests[i] + 1, i + 1)` of the sequence, and whose key coordinates lie in `{1, …, n}` and
time coordinates in `{1, …, requests.length}`. -/
def IsArborallySatisfiedSuperset {n : ℕ} (requests : List (Fin n)) (Y : Finset (ℝ × ℝ)) :
    Prop :=
  IsArborallySatisfied Y ∧
    (∀ i : Fin requests.length, ((requests[i].val : ℝ) + 1, (i.val : ℝ) + 1) ∈ Y) ∧
    (∀ p ∈ Y, ∃ key : Fin n, p.1 = (key.val : ℝ) + 1) ∧
    (∀ p ∈ Y, ∃ time : Fin requests.length, p.2 = (time.val : ℝ) + 1)

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
