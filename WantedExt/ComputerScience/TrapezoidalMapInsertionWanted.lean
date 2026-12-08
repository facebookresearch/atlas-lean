/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.TrapezoidalMap
public import CSLibExt.Algorithms.Lean.Geometry.TrapezoidalMapSize
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Set.Card

set_option autoImplicit false

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry

open scoped BigOperators

/-- The first `m` segments under insertion order `σ`: those `S j` whose rank
`(σ.symm j).val` is below `m`. For `m = 0` this is empty; for `m ≥ n` it is the
full set. -/
noncomputable def insertionPrefix {n : ℕ}
    (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (σ : Equiv.Perm (Fin n)) (m : ℕ) :
    Finset ((ℝ × ℝ) × (ℝ × ℝ)) := by
  classical
  exact (Finset.univ.filter (fun j : Fin n => (σ.symm j).val < m)).image S

/-- A prefix of the full segment set is a subset of it. -/
theorem insertionPrefix_subset {n : ℕ} (D : TrapezoidalMapInput)
    (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (hS : D.segments = Finset.univ.image S)
    (σ : Equiv.Perm (Fin n)) (m : ℕ) :
    insertionPrefix S σ m ⊆ D.segments := by
  classical
  rw [hS]
  unfold insertionPrefix
  exact Finset.image_subset_image (Finset.filter_subset _ _)

/-- The trapezoidal input induced by a subset of segments, keeping the same
enclosing rectangle. Ordering, containment, common-endpoint intersections and
distinct endpoint abscissas all persist to subsets. -/
def prefixInput (D : TrapezoidalMapInput)
    (T : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (hT : T ⊆ D.segments) :
    TrapezoidalMapInput :=
  { segments := T,
    lo := D.lo,
    hi := D.hi,
    width := D.width,
    height := D.height,
    ordered := fun s hs => D.ordered s (hT hs),
    inside := fun s hs => D.inside s (hT hs),
    meet := Set.Pairwise.mono (Finset.coe_subset.mpr hT) D.meet,
    endpoint_inj := Set.InjOn.mono (by
      intro x hx
      obtain ⟨s, hsT, hxs⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨s, hT hsT, hxs⟩) D.endpoint_inj }

/-- Faces of the trapezoidal map of a prefix of segments. -/
noncomputable def insertionFaces (D : TrapezoidalMapInput)
    (T : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (hT : T ⊆ D.segments) :
    Set (Set (ℝ × ℝ)) :=
  (trapezoidalMap (prefixInput D T hT)).val

/-- Number of new trapezoids created by the `(i.val + 1)`-st insertion: faces
present after the first `i.val + 1` segments that were absent after the first
`i.val`. Finiteness follows from `TrapezoidalMapInput.trapezoidalMap_size`. -/
noncomputable def newTrapezoids {n : ℕ} (D : TrapezoidalMapInput)
    (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (hS : D.segments = Finset.univ.image S)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  ((insertionFaces D (insertionPrefix S σ (i.val + 1))
      (insertionPrefix_subset D S hS σ (i.val + 1))) \
    (insertionFaces D (insertionPrefix S σ i.val)
      (insertionPrefix_subset D S hS σ i.val))).ncard

/-- **Expected number of trapezoids created by an insertion.** Fix a set `S` of
`n` segments satisfying the trapezoidal map input conditions (nonvertical,
strictly inside a positive-width positive-height rectangle, meeting only at
common endpoints, distinct endpoint abscissas), enumerated injectively by `S`.
Insert them one at a time in an order chosen uniformly at random among all `n!`
orders. For `i : Fin n`, let `k i σ` be the number of new trapezoids created
when the `(i.val + 1)`-st segment is inserted under order `σ`: faces of the map
of the first `i.val + 1` segments absent from the map of the first `i.val`.
Then the expectation of `k i` over the insertion order is `O(1)` for every `i`,
with an absolute constant independent of `n`, the segments and `i`. The
expectation is Mathlib's uniform average `𝔼` over `Equiv.Perm (Fin n)`.

Source: D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland,
Spring 2020, Lecture 8, the lemma that `E[k_i] = O(1)` by backwards analysis,
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf. -/
theorem_wanted expected_insertion_new_trapezoids_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (D : TrapezoidalMapInput)
        (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
        (hS : D.segments = Finset.univ.image S)
        (hInj : Function.Injective S) (i : Fin n),
        (𝔼 σ : Equiv.Perm (Fin n),
          ((newTrapezoids D S hS σ i : ℕ) : ℝ)) ≤ C

end Cslib.Algorithms.Lean.Geometry
