/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Set.Finite.Basic

/-!
# Vector addition systems

A vector addition system of dimension `k ≥ 1` is a pair `(v, A)` of a start vector `v ∈ ℤᵏ` and a
finite addition set `A ⊆ ℤᵏ` (`VectorAdditionSystem`). A path is a finite sequence `w₁, …, wₘ` with
`w₁ = v` and every difference `wᵢ₊₁ - wᵢ` in `A` (`VectorAdditionSystem.IsPath`). A vector
`w ∈ ℕᵏ` is reachable when some path ending in `w` has only nonnegative vectors on it; these form
the reachability set `R(v, A)` (`VectorAdditionSystem.reachabilitySet`), and the vectors below
some reachable vector form the coverability set `C(v, A)`
(`VectorAdditionSystem.coverabilitySet`). The covering problem asks whether a vector lies in
`C(v, A)`, and the boundedness problem whether `R(v, A)` is finite; each is given here by its set
of positive instances (`coveringProblem`, `boundednessProblem`). The size of a vector is the sum
of the binary lengths of its components (`VectorAdditionSystem.vectorSize`), and the size of a
finite set of vectors the sum of the sizes of its members (`VectorAdditionSystem.setSize`).

Vectors of `ℤᵏ` and `ℕᵏ` are functions `Fin k → ℤ` and `Fin k → ℕ`, compared componentwise.

## References

* C. Rackoff, *The covering and boundedness problems for vector addition systems*, Theoretical
  Computer Science 6 (1978), 223–231, Section 2, Definition 2.1 and the definitions of size and of
  the covering and boundedness problems after it.
* J. Esparza and M. Nielsen, *Decidability issues for Petri nets – a survey*, BRICS Report Series
  RS-94-8, Aarhus University, 1994, Section 1 (vector addition systems of Karp and Miller and
  their relation to Petri nets).
-/

@[expose] public section

namespace Cslib

/-- **Vector addition system.** A vector addition system of dimension `k ∈ ℕ⁺` is a pair `(v, A)`
of a *start vector* `v ∈ ℤᵏ` and a finite set `A ⊆ ℤᵏ`, the *addition set*.

Source: C. Rackoff, *The covering and boundedness problems for vector addition systems*,
Theoretical Computer Science 6 (1978), 223–231, Definition 2.1. -/
structure VectorAdditionSystem (k : ℕ) where
  /-- The dimension is positive. -/
  dimension_pos : 0 < k
  /-- The start vector `v ∈ ℤᵏ`. -/
  start : Fin k → ℤ
  /-- The finite addition set `A ⊆ ℤᵏ`. -/
  addition : Finset (Fin k → ℤ)

namespace VectorAdditionSystem

variable {k : ℕ} (V : VectorAdditionSystem k)

/-- **Paths.** A finite sequence `w₁, w₂, …, wₘ` of vectors in `ℤᵏ`, given as a list, is a path in
`(v, A)` of length `m ≥ 1` when `w₁ = v` and `wᵢ₊₁ - wᵢ ∈ A` for every `i < m`.

Source: C. Rackoff, *The covering and boundedness problems for vector addition systems*,
Theoretical Computer Science 6 (1978), 223–231, Definition 2.1. -/
def IsPath (w : List (Fin k → ℤ)) : Prop :=
  w.head? = some V.start ∧ w.IsChain fun a b => b - a ∈ V.addition

/-- **Reachable vectors.** A vector `w ∈ ℕᵏ` is reachable in `(v, A)` when there is a path in
`(v, A)` ending in `w` with only nonnegative vectors on it.

Source: C. Rackoff, *The covering and boundedness problems for vector addition systems*,
Theoretical Computer Science 6 (1978), 223–231, Definition 2.1. -/
def IsReachable (w : Fin k → ℕ) : Prop :=
  ∃ p : List (Fin k → ℤ), V.IsPath p ∧ p.getLast? = some (fun i => (w i : ℤ)) ∧
    ∀ u ∈ p, 0 ≤ u

/-- **Reachability set.** The set `R(v, A)` of the vectors of `ℕᵏ` reachable in `(v, A)`.

Source: C. Rackoff, *The covering and boundedness problems for vector addition systems*,
Theoretical Computer Science 6 (1978), 223–231, Definition 2.1. -/
def reachabilitySet : Set (Fin k → ℕ) := {w | V.IsReachable w}

/-- **Coverability set.** The set `C(v, A)` of the vectors `w ∈ ℕᵏ` with `w ≤ v₁` for some
`v₁ ∈ R(v, A)`, componentwise.

Source: C. Rackoff, *The covering and boundedness problems for vector addition systems*,
Theoretical Computer Science 6 (1978), 223–231, Definition 2.1. -/
def coverabilitySet : Set (Fin k → ℕ) := {w | ∃ v₁ ∈ V.reachabilitySet, w ≤ v₁}

/-- **Binary length of an integer.** The length of the binary representation of `|z|`, where the
length of `0` is `1`. The source does not say how a sign is counted; none is counted here.

Source: C. Rackoff, *The covering and boundedness problems for vector addition systems*,
Theoretical Computer Science 6 (1978), 223–231, Section 2 (the size of a vector). -/
def bitLength (z : ℤ) : ℕ := max 1 (Nat.size z.natAbs)

/-- **Size of a vector.** The sum of the lengths of the binary representations of the components
of `w ∈ ℤᵏ` (`bitLength`, the length of `0` being `1`).

Source: C. Rackoff, *The covering and boundedness problems for vector addition systems*,
Theoretical Computer Science 6 (1978), 223–231, Section 2. -/
def vectorSize (w : Fin k → ℤ) : ℕ := ∑ i, bitLength (w i)

/-- **Size of a finite set of vectors.** The sum of the sizes of the members of a finite set
`A ⊆ ℤᵏ` (`vectorSize`).

Source: C. Rackoff, *The covering and boundedness problems for vector addition systems*,
Theoretical Computer Science 6 (1978), 223–231, Section 2. -/
def setSize (A : Finset (Fin k → ℤ)) : ℕ := ∑ w ∈ A, vectorSize w

/-- **The start vector is reachable when it is nonnegative.** If the start vector `v` has no
negative component, then `v`, read in `ℕᵏ`, is reachable through the path of length one. -/
theorem toNat_start_mem_reachabilitySet (h : 0 ≤ V.start) :
    (fun i => (V.start i).toNat) ∈ V.reachabilitySet := by
  refine ⟨[V.start], ⟨rfl, List.isChain_singleton _⟩, ?_, ?_⟩
  · simp only [List.getLast?_singleton, Option.some.injEq]
    funext i
    exact (Int.toNat_of_nonneg (h i)).symm
  · intro u hu
    rw [List.mem_singleton] at hu
    exact hu ▸ h

/-- **A negative start component leaves nothing reachable.** If the start vector `v` has a
negative component, the reachability set is empty, since every path starts at `v`. -/
theorem reachabilitySet_eq_empty (h : ¬ 0 ≤ V.start) : V.reachabilitySet = ∅ := by
  ext w
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨p, ⟨hhead, -⟩, -, hnonneg⟩
  cases p with
  | nil => simp at hhead
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    exact h (hhead ▸ hnonneg a List.mem_cons_self)

/-- **Reachable vectors are coverable.** `R(v, A) ⊆ C(v, A)`. -/
theorem reachabilitySet_subset_coverabilitySet : V.reachabilitySet ⊆ V.coverabilitySet :=
  fun w hw => ⟨w, hw, le_rfl⟩

/-- **The coverability set is downward closed.** A vector of `ℕᵏ` below a coverable vector is
coverable. -/
theorem mem_coverabilitySet_of_le {w w' : Fin k → ℕ} (hw : w' ∈ V.coverabilitySet)
    (hle : w ≤ w') : w ∈ V.coverabilitySet := by
  obtain ⟨v₁, hv₁, hw'⟩ := hw
  exact ⟨v₁, hv₁, hle.trans hw'⟩

end VectorAdditionSystem

/-- **The covering problem.** Given a vector addition system `(v, A)` of dimension `k` and a vector
`v₁ ∈ ℕᵏ`, decide whether `v₁ ∈ C(v, A)`; the problem is given by its set of positive instances.

Source: C. Rackoff, *The covering and boundedness problems for vector addition systems*,
Theoretical Computer Science 6 (1978), 223–231, Section 2. -/
def coveringProblem (k : ℕ) : Set (VectorAdditionSystem k × (Fin k → ℕ)) :=
  {x | x.2 ∈ x.1.coverabilitySet}

/-- **The boundedness problem.** Given a vector addition system `(v, A)` of dimension `k`, decide
whether `R(v, A)` is finite; the problem is given by its set of positive instances.

Source: C. Rackoff, *The covering and boundedness problems for vector addition systems*,
Theoretical Computer Science 6 (1978), 223–231, Section 2. -/
def boundednessProblem (k : ℕ) : Set (VectorAdditionSystem k) :=
  {V | V.reachabilitySet.Finite}

end Cslib
