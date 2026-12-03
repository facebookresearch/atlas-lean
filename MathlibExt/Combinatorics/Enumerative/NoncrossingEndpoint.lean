/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card

/-!
# Endpoint distance of noncrossing partial matchings

Join successive points of a finite line and retain the chords as extra edges. The distance
studied by H. S. W. Han and C. M. Reidys, *The 5'-3' distance of RNA secondary structures*,
J. Comput. Biol. 19 (2012), 867–878, §2, is the graph distance between the two ends.
-/

namespace NoncrossingEndpoint

/-- A chord set on a finite line, with no adjacent endpoints, no repeated endpoint and no
crossing. An ordered pair is stored with the smaller endpoint first. -/
def Admissible {n : ℕ} (A : Finset (Fin n × Fin n)) : Prop :=
  (∀ p ∈ A, p.1.val + 1 < p.2.val) ∧
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
  ∀ p ∈ A, ∀ q ∈ A, ¬ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)

/-- A maximal stack has at least `r` arcs: from every innermost chord the first `r`
concentric, consecutive chords going outward are present. -/
def StackBound {n : ℕ} (r : ℕ) (A : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ A, (¬ ∃ q ∈ A, q.1.val = p.1.val + 1 ∧ p.2.val = q.2.val + 1) →
    ∀ j < r, ∃ q ∈ A, q.1.val + j = p.1.val ∧ q.2.val = p.2.val + j

/-- At stack bound one, every innermost chord witnesses its own stack. -/
theorem stackBound_one {n : ℕ} (A : Finset (Fin n × Fin n)) : StackBound 1 A := by
  intro p hp _ j hj
  obtain rfl : j = 0 := by omega
  exact ⟨p, hp, by simp, by simp⟩

/-- The simple graph consisting of the line edges and the specified chords. Loops are
excluded even on a raw chord set that is not admissible. -/
def graph {n : ℕ} (A : Finset (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i,j) ∈ A ∨ (j,i) ∈ A)
  symm := ⟨by rintro i j ⟨h, a | a | a | a⟩ <;> exact ⟨h.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The zero-length order has no endpoints. Its artificial value zero is never included
in a distance count. A singleton has two coincident endpoints and actual distance zero. -/
noncomputable def distance : (n : ℕ) → Finset (Fin n × Fin n) → ℕ
  | 0, _ => 0
  | n + 1, A => (graph A).dist 0 (Fin.last n)

theorem distance_one (A : Finset (Fin 1 × Fin 1)) : distance 1 A = 0 := by
  exact SimpleGraph.dist_self

/-- Number of admissible matchings of length `n` with stack bound `r`, including the empty
matching at length zero. The finite cardinality is unweighted. -/
noncomputable def total (r n : ℕ) : ℕ :=
  Nat.card {A : Finset (Fin n × Fin n) // Admissible A ∧ StackBound r A}

/-- Number with a specified endpoint distance. At length zero there is no such statistic. -/
noncomputable def count (r n d : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.card {A : Finset (Fin n × Fin n) //
    Admissible A ∧ StackBound r A ∧ distance n A = d}

@[simp] theorem count_zero (r d : ℕ) : count r 0 d = 0 := by simp [count]

end NoncrossingEndpoint
