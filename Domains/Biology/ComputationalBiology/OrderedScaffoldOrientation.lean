/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
import Mathlib.Tactic.Abel

/-!
# Orientation of ordered scaffolds

Following S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), this file models assemblies of
scaffolds whose order is known and whose strands may be unknown, their realizations, and the
orientation of ordered scaffolds (OOS) problem.

## Model

Scaffolds are the elements of a linearly ordered type `S`; the extremity `(s, true)` is the head
`s^h` of `s` and `(s, false)` its tail `s^t`. An assembly point `(s_i, s_j)` with `s_i < s_j`
carries an optional orientation for each scaffold (`some true` for `→`, `some false` for `←`),
and its realizations `R(p)` are the pairs of orientations agreeing with the known ones. An
assembly is a family `A : Fin k → AssemblyPoint S`, and a realization of it is a family `q` with
`q i ∈ R(A i)`. The oriented point `(A i, q i)` uses the extremities `leftEnd (A i) (q i)` and
`rightEnd (A i) (q i)`, and two oriented points conflict when they share an extremity. The order
multigraph `OG(A)` has one edge per point, and `contractedOrderGraph A` is the simple graph
`COG(A)` obtained by merging its parallel edges.

For a realization `q`, `partner A q e` is the other extremity of the point that uses `e`, so the
walk of `departure` and `arrival` alternates the adjacency edges and the scaffold edges of the
scaffold assembly graph. A realization `b` of an assembly point `o` has a consistent orientation
with `q` when the walk that leaves `o.fst` through `leftEnd o b` enters `o.snd` through
`rightEnd o b`, and the OOS objective `oosValue A O w q` is the total weight of the
orientation-imposing points `O l` with a consistent orientation.

## Main statements

* `card_realizations`: an assembly point has `2 ^ u` realizations, where `u` is the number of its
  scaffolds of unknown orientation.
* `IsNonConflictingRealization.isNonBranching` (Lemma 1): if an assembly has a non-conflicting
  realization, its order multigraph is non-branching.
* `exists_isNonConflictingRealization_iff` (Theorem 2): an assembly has a non-conflicting
  realization if and only if it is non-conflicting or semi-conflicting and its order multigraph is
  non-branching.
* `card_nonConflictingRealizations` (Corollary 3): if an assembly has a non-conflicting
  realization, it has exactly `2 ^ |S_u(A)|` of them.
* `IsConsistent.reachable` and `isConsistent_congr` (Lemma 9): a consistent point has its two
  scaffolds in one connected component of the order graph, and, for realizations that agree on
  every point whose first scaffold lies in that component, it is consistent with both or with
  neither.
* `isOOSSolution_glue` (Theorem 10): if, for every connected component `c` of the order graph,
  `Q c` is a non-conflicting realization maximizing the weight of the consistent points with first
  scaffold in `c`, then the concatenation `glue A Q` solves the OOS instance.
* `isOOSSolution_circular_iff` (Lemma 7): on the circular genome `circularGenome n` with unknown
  orientations, every non-conflicting realization comes from strands `σ`, the edge constraint
  `(→u, ←v)` is consistent exactly when `σ u ≠ σ v`, and `circularRealization n σ` is an OOS
  solution for the constraints of an edge list exactly when `{x | σ x = true}` is a maximum cut.
* `isOOSSolution_linear_iff` (Lemma 6): on the linear genome `linearGenome n`, for constraints whose
  scaffolds lie among `0, …, n`, a point is consistent with `linearRealization n σ` exactly when
  `(σ o.fst, σ o.snd)` realizes it, a conjunction of two literals for an oriented point, so OOS
  solutions are the strands maximizing the weight of satisfied conjunctions.

The decision problems `oosDec`, `oosLinearDec`, `oosCircularDec` and `noosDec` are read through the
canonical bitstring encoding of `OOSInstance`; their NP-hardness and the polynomial-time
solvability of the non-branching case are recorded in
`WantedExt.Biology.ComputationalBiology.OrderedScaffoldOrientationWanted`.

## Conventions

A realization is recorded point by point, as the family `q`. The statements hold for arbitrary
families of assembly points, with no properness assumption. The scaffolds of the linear genome
are the natural numbers `0, …, n` and those of the circular genome are `Fin (n + 3)`.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation

open Finset

/-! ## Assembly points and realizations -/

/-- **Scaffold extremity.** The extremity `(s, true)` is the head `s^h` of the scaffold `s` and
`(s, false)` is its tail `s^t`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 2. -/
abbrev Extremity (S : Type*) := S × Bool

/-- **Assembly point between two scaffolds.** An assembly point `(s_i, s_j)` is an adjacency
between the scaffolds `fst = s_i` and `snd = s_j`, written with `s_i < s_j`. The field
`fstOrient` is `some true` when `s_i` is known to be in its original orientation (written
`→s_i`), `some false` when it is known to be reverse-complemented (`←s_i`), and `none` when its
orientation is unknown; `sndOrient` records the orientation of `s_j` in the same way. The point
is oriented when both fields are `some`, semi-oriented when exactly one is, and unoriented when
neither is.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 2. -/
structure AssemblyPoint (S : Type*) [LinearOrder S] where
  fst : S
  snd : S
  fstOrient : Option Bool
  sndOrient : Option Bool
  fst_lt_snd : fst < snd
deriving DecidableEq

variable {S : Type*} [LinearOrder S]

/-- **Realizations of an assembly point.** `realizations p` is the set `R(p)` of pairs
`(b₁, b₂)` of orientations of `s_i = p.fst` and `s_j = p.snd` (`true` for `→`, `false` for `←`)
that agree with every known orientation of `p`: `b₁` is free when `p.fstOrient = none` and equals
it otherwise, and likewise for `b₂` and `p.sndOrient`. The pair `(b₁, b₂)` stands for the oriented
assembly point obtained from `p` by orienting its unoriented scaffolds.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 2, Eq. (1). -/
def realizations (p : AssemblyPoint S) : Finset (Bool × Bool) :=
  univ.filter fun b =>
    (p.fstOrient = none ∨ p.fstOrient = some b.1) ∧ (p.sndOrient = none ∨ p.sndOrient = some b.2)

/-- **Extremity of the first scaffold in a realization.** For a realization `b` of the assembly
point `p`, `leftEnd p b = (p.fst, b.1)`: the head of `s_i` when `s_i` is forward and its tail when
it is reversed, so that `(→s_i, →s_j)` is the adjacency `(s_i^h, s_j^t)`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 2. -/
def leftEnd (p : AssemblyPoint S) (b : Bool × Bool) : Extremity S := (p.fst, b.1)

/-- **Extremity of the second scaffold in a realization.** For a realization `b` of the assembly
point `p`, `rightEnd p b = (p.snd, !b.2)`: the tail of `s_j` when `s_j` is forward and its head
when it is reversed.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 2. -/
def rightEnd (p : AssemblyPoint S) (b : Bool × Bool) : Extremity S := (p.snd, !b.2)

/-- **Conflicting oriented assembly points.** The oriented assembly points given by the
realization `b` of `p` and the realization `b'` of `p'` conflict when they involve the same
extremity of a common scaffold: one of `leftEnd p b`, `rightEnd p b` equals one of `leftEnd p' b'`,
`rightEnd p' b'`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 2. -/
def OrientedConflict (p : AssemblyPoint S) (b : Bool × Bool) (p' : AssemblyPoint S)
    (b' : Bool × Bool) : Prop :=
  leftEnd p b = leftEnd p' b' ∨ leftEnd p b = rightEnd p' b' ∨ rightEnd p b = leftEnd p' b' ∨
    rightEnd p b = rightEnd p' b'

instance (p : AssemblyPoint S) (b : Bool × Bool) (p' : AssemblyPoint S) (b' : Bool × Bool) :
    Decidable (OrientedConflict p b p' b') :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- **Conflicting pair of assembly points.** Two assembly points `p` and `p'` are conflicting
when every pair of realizations `b ∈ R(p)`, `b' ∈ R(p')` gives conflicting oriented assembly
points.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 2. -/
def IsConflictingPair (p p' : AssemblyPoint S) : Prop :=
  ∀ b ∈ realizations p, ∀ b' ∈ realizations p', OrientedConflict p b p' b'

/-- **Semi-conflicting pair of assembly points.** Two assembly points `p` and `p'` are
semi-conflicting when some, but not every, pair of realizations `b ∈ R(p)`, `b' ∈ R(p')` gives
conflicting oriented assembly points.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 2. -/
def IsSemiConflictingPair (p p' : AssemblyPoint S) : Prop :=
  (∃ b ∈ realizations p, ∃ b' ∈ realizations p', OrientedConflict p b p' b') ∧
    ∃ b ∈ realizations p, ∃ b' ∈ realizations p', ¬ OrientedConflict p b p' b'

/-- **Non-conflicting pair of assembly points.** Two assembly points `p` and `p'` are
non-conflicting when no pair of realizations `b ∈ R(p)`, `b' ∈ R(p')` gives conflicting oriented
assembly points.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 2. -/
def IsNonConflictingPair (p p' : AssemblyPoint S) : Prop :=
  ∀ b ∈ realizations p, ∀ b' ∈ realizations p', ¬ OrientedConflict p b p' b'

instance (p p' : AssemblyPoint S) : Decidable (IsConflictingPair p p') :=
  inferInstanceAs (Decidable (∀ b ∈ realizations p, ∀ b' ∈ realizations p', _))

instance (p p' : AssemblyPoint S) : Decidable (IsSemiConflictingPair p p') :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (p p' : AssemblyPoint S) : Decidable (IsNonConflictingPair p p') :=
  inferInstanceAs (Decidable (∀ b ∈ realizations p, ∀ b' ∈ realizations p', _))

variable {k : ℕ}

/-- **Non-conflicting assembly.** An assembly, a family `A 0, …, A (k - 1)` of assembly points,
is non-conflicting when every two of its points with different indices are non-conflicting.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 2. -/
def IsNonConflicting (A : Fin k → AssemblyPoint S) : Prop :=
  ∀ i j, i ≠ j → IsNonConflictingPair (A i) (A j)

/-- **Semi-conflicting assembly.** An assembly `A 0, …, A (k - 1)` is semi-conflicting when every
two of its points with different indices are non-conflicting or semi-conflicting, and at least one
such pair is semi-conflicting.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 2. -/
def IsSemiConflicting (A : Fin k → AssemblyPoint S) : Prop :=
  (∀ i j, i ≠ j → IsNonConflictingPair (A i) (A j) ∨ IsSemiConflictingPair (A i) (A j)) ∧
    ∃ i j, i ≠ j ∧ IsSemiConflictingPair (A i) (A j)

instance (A : Fin k → AssemblyPoint S) : Decidable (IsNonConflicting A) :=
  inferInstanceAs (Decidable (∀ i j, i ≠ j → IsNonConflictingPair (A i) (A j)))

instance (A : Fin k → AssemblyPoint S) : Decidable (IsSemiConflicting A) :=
  inferInstanceAs (Decidable (_ ∧ ∃ i j, i ≠ j ∧ IsSemiConflictingPair (A i) (A j)))

/-- **Realization of an assembly.** A realization of the assembly `A 0, …, A (k - 1)` is recorded
point by point as a family `q` with `q i ∈ R(A i)` for every `i`: the `i`-th oriented point
realizes `A i`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.1. -/
def IsRealization (A : Fin k → AssemblyPoint S) (q : Fin k → Bool × Bool) : Prop :=
  ∀ i, q i ∈ realizations (A i)

/-- **Non-conflicting realization of an assembly.** A realization `q` of the assembly `A` is
non-conflicting, `q ∈ NR(A)`, when the oriented points `(A i, q i)` and `(A j, q j)` do not
conflict for any two indices `i ≠ j`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.1. -/
def IsNonConflictingRealization (A : Fin k → AssemblyPoint S) (q : Fin k → Bool × Bool) :
    Prop :=
  IsRealization A q ∧ ∀ i j, i ≠ j → ¬ OrientedConflict (A i) (q i) (A j) (q j)

instance (A : Fin k → AssemblyPoint S) (q : Fin k → Bool × Bool) :
    Decidable (IsRealization A q) :=
  inferInstanceAs (Decidable (∀ i, q i ∈ realizations (A i)))

instance (A : Fin k → AssemblyPoint S) : DecidablePred (IsNonConflictingRealization A) :=
  fun q => inferInstanceAs (Decidable (IsRealization A q ∧ ∀ i j, i ≠ j → _))

/-- **Scaffold of an assembly point.** The scaffold `s` belongs to the assembly point `p` when it
is one of its two scaffolds, `p.fst = s` or `p.snd = s`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 2. -/
def Involves (s : S) (p : AssemblyPoint S) : Prop := p.fst = s ∨ p.snd = s

instance (s : S) (p : AssemblyPoint S) : Decidable (Involves s p) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- **Degree in the order multigraph.** The order multigraph `OG(A)` has one edge
`(A i).fst — (A i).snd` for every index `i`, so the degree of the scaffold `s`, counted with
multiplicity, is the number of indices `i` such that `s` belongs to `A i`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.1. -/
def ogDegree (A : Fin k → AssemblyPoint S) (s : S) : ℕ :=
  (univ.filter fun i => Involves s (A i)).card

/-- **Non-branching order multigraph.** The order multigraph `OG(A)` is non-branching when every
scaffold has degree at most `2` in it, `ogDegree A s ≤ 2`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.1. -/
def IsNonBranching (A : Fin k → AssemblyPoint S) : Prop := ∀ s, ogDegree A s ≤ 2

instance [Fintype S] (A : Fin k → AssemblyPoint S) : Decidable (IsNonBranching A) :=
  inferInstanceAs (Decidable (∀ s, ogDegree A s ≤ 2))

/-! ### Basic facts about realizations -/

private theorem mem_realizations {p : AssemblyPoint S} {b : Bool × Bool} :
    b ∈ realizations p ↔ (p.fstOrient = none ∨ p.fstOrient = some b.1) ∧
      (p.sndOrient = none ∨ p.sndOrient = some b.2) := by
  simp [realizations]

/-- **Number of realizations of an assembly point.** An assembly point has `1`, `2` or `4`
realizations according as it is oriented, semi-oriented or unoriented: `|R(p)|` is `2` to the
number of its scaffolds whose orientation is unknown.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 2, Eq. (1). -/
theorem card_realizations (p : AssemblyPoint S) :
    (realizations p).card =
      2 ^ ((if p.fstOrient = none then 1 else 0) + (if p.sndOrient = none then 1 else 0)) := by
  rcases p with ⟨a, b, o₁, o₂, h⟩
  rcases o₁ with _ | _ | _ <;> rcases o₂ with _ | _ | _ <;> rfl

private theorem default_mem_realizations (p : AssemblyPoint S) :
    (p.fstOrient.getD true, p.sndOrient.getD true) ∈ realizations p := by
  rw [mem_realizations]
  rcases p with ⟨a, b, o₁, o₂, h⟩
  rcases o₁ with _ | _ <;> rcases o₂ with _ | _ <;> simp

private theorem realizations_nonempty (p : AssemblyPoint S) : (realizations p).Nonempty :=
  ⟨_, default_mem_realizations p⟩

private theorem mix_mem_realizations {p : AssemblyPoint S} {b c : Bool × Bool}
    (hb : b ∈ realizations p) (hc : c ∈ realizations p) : (b.1, c.2) ∈ realizations p := by
  rw [mem_realizations] at *
  exact ⟨hb.1, hc.2⟩

-- The extremity of the scaffold `s` used by the oriented point `(p, b)`, as a head (`true`) or a
-- tail (`false`); meaningful when `s` belongs to `p`.
private def extremityAt (p : AssemblyPoint S) (b : Bool × Bool) (s : S) : Bool :=
  if p.fst = s then b.1 else !b.2

private theorem extremityAt_fst (p : AssemblyPoint S) (b : Bool × Bool) :
    extremityAt p b p.fst = b.1 := by
  simp [extremityAt]

private theorem extremityAt_snd (p : AssemblyPoint S) (b : Bool × Bool) :
    extremityAt p b p.snd = !b.2 := by
  simp [extremityAt, p.fst_lt_snd.ne]

private theorem orientedConflict_iff {p p' : AssemblyPoint S} {b b' : Bool × Bool} :
    OrientedConflict p b p' b' ↔
      ∃ s, Involves s p ∧ Involves s p' ∧ extremityAt p b s = extremityAt p' b' s := by
  have h1 := p.fst_lt_snd.ne
  have h2 := p'.fst_lt_snd.ne
  constructor
  · rintro (h | h | h | h) <;>
      simp only [leftEnd, rightEnd, Prod.mk.injEq] at h <;> obtain ⟨h₁, h₂⟩ := h
    · exact ⟨p.fst, Or.inl rfl, Or.inl h₁.symm, by simp [extremityAt, h₁, h₂]⟩
    · exact ⟨p.fst, Or.inl rfl, Or.inr h₁.symm, by
        rw [extremityAt_fst, h₁, extremityAt_snd, h₂]⟩
    · exact ⟨p.snd, Or.inr rfl, Or.inl h₁.symm, by
        rw [extremityAt_snd, h₁, extremityAt_fst, h₂]⟩
    · exact ⟨p.snd, Or.inr rfl, Or.inr h₁.symm, by
        rw [extremityAt_snd, h₁, extremityAt_snd, h₂]⟩
  · rintro ⟨s, hs, hs', he⟩
    rcases hs with rfl | rfl <;> rcases hs' with h | h
    · left; simp only [leftEnd, Prod.mk.injEq]
      exact ⟨h.symm, by rw [extremityAt_fst, ← h, extremityAt_fst] at he; exact he⟩
    · right; left; simp only [leftEnd, rightEnd, Prod.mk.injEq]
      exact ⟨h.symm, by rw [extremityAt_fst, ← h, extremityAt_snd] at he; exact he⟩
    · right; right; left; simp only [leftEnd, rightEnd, Prod.mk.injEq]
      exact ⟨h.symm, by rw [extremityAt_snd, ← h, extremityAt_fst] at he; exact he⟩
    · right; right; right; simp only [rightEnd, Prod.mk.injEq]
      refine ⟨h.symm, ?_⟩
      rw [extremityAt_snd, ← h, extremityAt_snd] at he
      simpa using he

private theorem extremityAt_eq_of_ncr {A : Fin k → AssemblyPoint S} {q : Fin k → Bool × Bool}
    (hq : IsNonConflictingRealization A q) {s : S} {i j : Fin k} (hi : Involves s (A i))
    (hj : Involves s (A j)) (h : extremityAt (A i) (q i) s = extremityAt (A j) (q j) s) :
    i = j := by
  by_contra hne
  exact hq.2 i j hne (orientedConflict_iff.2 ⟨s, hi, hj, h⟩)

/-! ### Lemma 1, Theorem 2 and Corollary 3 -/

/-- **A non-conflicting realization forces a non-branching order multigraph.** If the assembly `A`
has a non-conflicting realization `q`, then every scaffold lies in at most two points of `A`, so
the order multigraph `OG(A)` is non-branching.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.1, Lemma 1. -/
theorem IsNonConflictingRealization.isNonBranching {A : Fin k → AssemblyPoint S}
    {q : Fin k → Bool × Bool} (hq : IsNonConflictingRealization A q) : IsNonBranching A := by
  intro s
  unfold ogDegree
  calc (univ.filter fun i => Involves s (A i)).card ≤ (univ : Finset Bool).card := by
        refine Finset.card_le_card_of_injOn (fun i => extremityAt (A i) (q i) s) ?_ ?_
        · intro i _
          simp
        · intro i hi j hj hij
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
          exact extremityAt_eq_of_ncr hq hi hj hij
    _ = 2 := rfl

private theorem not_isConflictingPair_iff (p p' : AssemblyPoint S) :
    ¬ IsConflictingPair p p' ↔ IsNonConflictingPair p p' ∨ IsSemiConflictingPair p p' := by
  classical
  constructor
  · intro h
    have hex : ∃ b ∈ realizations p, ∃ b' ∈ realizations p', ¬ OrientedConflict p b p' b' := by
      by_contra hne
      apply h
      intro b hb b' hb'
      by_contra hc
      exact hne ⟨b, hb, b', hb', hc⟩
    by_cases hc : ∃ b ∈ realizations p, ∃ b' ∈ realizations p', OrientedConflict p b p' b'
    · exact Or.inr ⟨hc, hex⟩
    · left
      intro b hb b' hb' hcon
      exact hc ⟨b, hb, b', hb', hcon⟩
  · rintro (h | h) hc
    · obtain ⟨b, hb⟩ := realizations_nonempty p
      obtain ⟨b', hb'⟩ := realizations_nonempty p'
      exact h b hb b' hb' (hc b hb b' hb')
    · obtain ⟨b, hb, b', hb', hn⟩ := h.2
      exact hn (hc b hb b' hb')

private theorem nonConflicting_or_semi_iff (A : Fin k → AssemblyPoint S) :
    (IsNonConflicting A ∨ IsSemiConflicting A) ↔
      ∀ i j, i ≠ j → ¬ IsConflictingPair (A i) (A j) := by
  classical
  constructor
  · rintro (h | h) i j hij
    · exact (not_isConflictingPair_iff _ _).2 (Or.inl (h i j hij))
    · exact (not_isConflictingPair_iff _ _).2 (h.1 i j hij)
  · intro h
    by_cases hs : ∃ i j, i ≠ j ∧ IsSemiConflictingPair (A i) (A j)
    · exact Or.inr ⟨fun i j hij => (not_isConflictingPair_iff _ _).1 (h i j hij), hs⟩
    · left
      intro i j hij
      rcases (not_isConflictingPair_iff _ _).1 (h i j hij) with h' | h'
      · exact h'
      · exact absurd ⟨i, j, hij, h'⟩ hs

-- A choice, for every point `A i` containing the scaffold `s`, of the extremity of `s` it uses,
-- allowed by a realization of `A i`, with distinct choices for distinct points.
private theorem exists_local_choice (A : Fin k → AssemblyPoint S)
    (hc : ∀ i j, i ≠ j → ¬ IsConflictingPair (A i) (A j)) (hb : IsNonBranching A) (s : S) :
    ∃ f : Fin k → Bool,
      (∀ i, Involves s (A i) → ∃ b ∈ realizations (A i), extremityAt (A i) b s = f i) ∧
        ∀ i j, i ≠ j → Involves s (A i) → Involves s (A j) → f i ≠ f j := by
  classical
  have hmem : ∀ i, i ∈ univ.filter (fun i => Involves s (A i)) ↔ Involves s (A i) := by simp
  have hcard : (univ.filter fun i => Involves s (A i)).card ≤ 2 := hb s
  rcases (by omega : (univ.filter fun i => Involves s (A i)).card = 0 ∨
      (univ.filter fun i => Involves s (A i)).card = 1 ∨
      (univ.filter fun i => Involves s (A i)).card = 2) with h0 | h1 | h2
  · have hno : ∀ i, ¬ Involves s (A i) := by
      intro i hi
      have := (hmem i).2 hi
      rw [Finset.card_eq_zero.1 h0] at this
      simp at this
    exact ⟨fun _ => true, fun i hi => absurd hi (hno i), fun i _ _ hi => absurd hi (hno i)⟩
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 h1
    have hone : ∀ i, Involves s (A i) → i = i₀ := by
      intro i hi
      have := (hmem i).2 hi
      rw [hi₀] at this
      simpa using this
    obtain ⟨b, hb⟩ := realizations_nonempty (A i₀)
    refine ⟨fun _ => extremityAt (A i₀) b s, ?_, ?_⟩
    · intro i hi
      obtain rfl := hone i hi
      exact ⟨b, hb, rfl⟩
    · intro i j hij hi hj
      exact absurd ((hone i hi).trans (hone j hj).symm) hij
  · obtain ⟨i₀, j₀, hne, hij⟩ := Finset.card_eq_two.1 h2
    have htwo : ∀ i, Involves s (A i) → i = i₀ ∨ i = j₀ := by
      intro i hi
      have := (hmem i).2 hi
      rw [hij] at this
      simpa using this
    have hsi : Involves s (A i₀) := (hmem i₀).1 (by rw [hij]; simp)
    have hsj : Involves s (A j₀) := (hmem j₀).1 (by rw [hij]; simp)
    have hex : ∃ b ∈ realizations (A i₀), ∃ c ∈ realizations (A j₀),
        ¬ OrientedConflict (A i₀) b (A j₀) c := by
      by_contra hne'
      apply hc i₀ j₀ hne
      intro b hb c hc'
      by_contra hcon
      exact hne' ⟨b, hb, c, hc', hcon⟩
    obtain ⟨b, hb, c, hc', hbc⟩ := hex
    have hdiff : extremityAt (A i₀) b s ≠ extremityAt (A j₀) c s := fun he =>
      hbc (orientedConflict_iff.2 ⟨s, hsi, hsj, he⟩)
    refine ⟨fun l => if l = i₀ then extremityAt (A i₀) b s else extremityAt (A j₀) c s, ?_, ?_⟩
    · intro i hi
      rcases htwo i hi with rfl | rfl
      · exact ⟨b, hb, by simp⟩
      · exact ⟨c, hc', by simp [Ne.symm hne]⟩
    · intro i j hij' hi hj
      rcases htwo i hi with rfl | rfl <;> rcases htwo j hj with rfl | rfl
      · exact absurd rfl hij'
      · simpa [Ne.symm hne] using hdiff
      · simpa [Ne.symm hne] using Ne.symm hdiff
      · exact absurd rfl hij'

/-- **Existence of a non-conflicting realization.** An assembly `A` has a non-conflicting
realization if and only if `A` is non-conflicting or semi-conflicting and its order multigraph
`OG(A)` is non-branching.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.1, Theorem 2. -/
theorem exists_isNonConflictingRealization_iff (A : Fin k → AssemblyPoint S) :
    (∃ q, IsNonConflictingRealization A q) ↔
      (IsNonConflicting A ∨ IsSemiConflicting A) ∧ IsNonBranching A := by
  rw [nonConflicting_or_semi_iff]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨fun i j hij hc => hq.2 i j hij (hc (q i) (hq.1 i) (q j) (hq.1 j)), hq.isNonBranching⟩
  · rintro ⟨hc, hb⟩
    choose g hg using exists_local_choice A hc hb
    have hpt : ∀ i, ∃ b ∈ realizations (A i), b.1 = g (A i).fst i ∧ (!b.2) = g (A i).snd i := by
      intro i
      obtain ⟨b, hb, hb'⟩ := (hg (A i).fst).1 i (Or.inl rfl)
      obtain ⟨c, hc, hc'⟩ := (hg (A i).snd).1 i (Or.inr rfl)
      refine ⟨(b.1, c.2), mix_mem_realizations hb hc, ?_, ?_⟩
      · rw [extremityAt_fst] at hb'
        exact hb'
      · rw [extremityAt_snd] at hc'
        exact hc'
    choose q hq using hpt
    have hext : ∀ i s, Involves s (A i) → extremityAt (A i) (q i) s = g s i := by
      intro i s hs
      rcases hs with rfl | rfl
      · rw [extremityAt_fst]
        exact (hq i).2.1
      · rw [extremityAt_snd]
        exact (hq i).2.2
    refine ⟨q, fun i => (hq i).1, fun i j hij hcon => ?_⟩
    obtain ⟨s, hsi, hsj, he⟩ := orientedConflict_iff.1 hcon
    rw [hext i s hsi, hext j s hsj] at he
    exact (hg s).2 i j hij hsi hsj he

/-- **Scaffolds of an assembly.** `scaffolds A` is the set `S(A)` of scaffolds that belong to some
point of the assembly `A`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 2. -/
def scaffolds (A : Fin k → AssemblyPoint S) : Finset S :=
  univ.image (fun i => (A i).fst) ∪ univ.image (fun i => (A i).snd)

/-- **Orientation of a scaffold in an oriented point.** For the realization `b` of the assembly
point `p`, `orientationIn p b s` is `some b.1` when `s = p.fst`, `some b.2` when `s = p.snd`, and
`none` when `s` does not belong to `p`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.1. -/
def orientationIn (p : AssemblyPoint S) (b : Bool × Bool) (s : S) : Option Bool :=
  if p.fst = s then some b.1 else if p.snd = s then some b.2 else none

/-- **Scaffold of varying orientation.** The scaffold `s` has varying orientation in the assembly
`A` when two non-conflicting realizations `q`, `q'` of `A` and an index `i` give `s` different
orientations in the oriented points `(A i, q i)` and `(A i, q' i)`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.1. -/
def IsVaryingScaffold (A : Fin k → AssemblyPoint S) (s : S) : Prop :=
  ∃ q q', IsNonConflictingRealization A q ∧ IsNonConflictingRealization A q' ∧
    ∃ i, orientationIn (A i) (q i) s ≠ orientationIn (A i) (q' i) s

instance (A : Fin k → AssemblyPoint S) : DecidablePred (IsVaryingScaffold A) := fun s =>
  inferInstanceAs (Decidable (∃ q q', IsNonConflictingRealization A q ∧
    IsNonConflictingRealization A q' ∧
      ∃ i, orientationIn (A i) (q i) s ≠ orientationIn (A i) (q' i) s))

/-- **Scaffolds of varying orientation.** `varyingScaffolds A` is the set `S_u(A)` of scaffolds of
`A` whose orientation varies across the non-conflicting realizations of `A`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.1. -/
def varyingScaffolds (A : Fin k → AssemblyPoint S) : Finset S :=
  (scaffolds A).filter (IsVaryingScaffold A)

private theorem mem_scaffolds {A : Fin k → AssemblyPoint S} {s : S} :
    s ∈ scaffolds A ↔ ∃ i, Involves s (A i) := by
  simp only [scaffolds, mem_union, mem_image, mem_univ, true_and, Involves]
  constructor
  · rintro (⟨i, h⟩ | ⟨i, h⟩)
    · exact ⟨i, Or.inl h⟩
    · exact ⟨i, Or.inr h⟩
  · rintro ⟨i, h | h⟩
    · exact Or.inl ⟨i, h⟩
    · exact Or.inr ⟨i, h⟩

private theorem orientationIn_eq_iff (p : AssemblyPoint S) (b c : Bool × Bool) (s : S) :
    orientationIn p b s = orientationIn p c s ↔
      (Involves s p → extremityAt p b s = extremityAt p c s) := by
  unfold orientationIn extremityAt Involves
  by_cases h1 : p.fst = s
  · simp [h1]
  · by_cases h2 : p.snd = s <;> simp [h1, h2]

private theorem all_or_nothing {A : Fin k → AssemblyPoint S} {q q' : Fin k → Bool × Bool}
    (hq : IsNonConflictingRealization A q) (hq' : IsNonConflictingRealization A q') {s : S}
    {i j : Fin k} (hi : Involves s (A i)) (hj : Involves s (A j))
    (h : extremityAt (A j) (q j) s ≠ extremityAt (A j) (q' j) s) :
    extremityAt (A i) (q i) s ≠ extremityAt (A i) (q' i) s := by
  by_cases hij : i = j
  · subst hij
    exact h
  · have h1 : extremityAt (A i) (q i) s ≠ extremityAt (A j) (q j) s := fun he =>
      hij (extremityAt_eq_of_ncr hq hi hj he)
    have h2 : extremityAt (A i) (q' i) s ≠ extremityAt (A j) (q' j) s := fun he =>
      hij (extremityAt_eq_of_ncr hq' hi hj he)
    revert h h1 h2
    generalize extremityAt (A i) (q i) s = a
    generalize extremityAt (A j) (q j) s = b
    generalize extremityAt (A i) (q' i) s = c
    generalize extremityAt (A j) (q' j) s = d
    decide +revert

-- The scaffold `s` is oriented in no point of `A`.
private def IsFree (A : Fin k → AssemblyPoint S) (s : S) : Prop :=
  ∀ i, ((A i).fst = s → (A i).fstOrient = none) ∧ ((A i).snd = s → (A i).sndOrient = none)

private theorem isFree_of_isVarying {A : Fin k → AssemblyPoint S} {s : S}
    (h : IsVaryingScaffold A s) : IsFree A s := by
  obtain ⟨q, q', hq, hq', i, hi⟩ := h
  rw [Ne, orientationIn_eq_iff, not_imp] at hi
  obtain ⟨hsi, hne⟩ := hi
  intro j
  constructor
  · intro hj
    have hdiff := all_or_nothing hq hq' (Or.inl hj) hsi hne
    rw [← hj, extremityAt_fst, extremityAt_fst] at hdiff
    have h1 := mem_realizations.1 (hq.1 j)
    have h2 := mem_realizations.1 (hq'.1 j)
    rcases h1.1 with h | h
    · exact h
    · rcases h2.1 with h' | h'
      · exact h'
      · exact absurd (Option.some.inj (h.symm.trans h')) hdiff
  · intro hj
    have hdiff := all_or_nothing hq hq' (Or.inr hj) hsi hne
    rw [← hj, extremityAt_snd, extremityAt_snd] at hdiff
    have h1 := mem_realizations.1 (hq.1 j)
    have h2 := mem_realizations.1 (hq'.1 j)
    rcases h1.2 with h | h
    · exact h
    · rcases h2.2 with h' | h'
      · exact h'
      · exact absurd (by rw [Option.some.inj (h.symm.trans h')]) hdiff

-- Reverse, in every point, the scaffolds of `T`.
private def flipAt (A : Fin k → AssemblyPoint S) (q : Fin k → Bool × Bool) (T : Finset S) :
    Fin k → Bool × Bool := fun i =>
  (if (A i).fst ∈ T then !(q i).1 else (q i).1, if (A i).snd ∈ T then !(q i).2 else (q i).2)

private theorem extremityAt_flipAt (A : Fin k → AssemblyPoint S) (q : Fin k → Bool × Bool)
    (T : Finset S) (i : Fin k) {s : S} (hs : Involves s (A i)) :
    extremityAt (A i) (flipAt A q T i) s =
      if s ∈ T then !extremityAt (A i) (q i) s else extremityAt (A i) (q i) s := by
  rcases hs with rfl | rfl
  · simp only [extremityAt_fst, flipAt]
  · simp only [extremityAt_snd, flipAt]
    split_ifs <;> rfl

private theorem eq_of_extremityAt {p : AssemblyPoint S} {b c : Bool × Bool}
    (h1 : extremityAt p b p.fst = extremityAt p c p.fst)
    (h2 : extremityAt p b p.snd = extremityAt p c p.snd) : b = c := by
  rw [extremityAt_fst, extremityAt_fst] at h1
  rw [extremityAt_snd, extremityAt_snd] at h2
  exact Prod.ext h1 (by simpa using h2)

private theorem flipAt_isNCR {A : Fin k → AssemblyPoint S} {q : Fin k → Bool × Bool}
    (hq : IsNonConflictingRealization A q) {T : Finset S} (hT : ∀ s ∈ T, IsFree A s) :
    IsNonConflictingRealization A (flipAt A q T) := by
  refine ⟨fun i => ?_, fun i j hij hcon => ?_⟩
  · have h := mem_realizations.1 (hq.1 i)
    rw [mem_realizations]
    constructor
    · by_cases hf : (A i).fst ∈ T
      · exact Or.inl ((hT _ hf i).1 rfl)
      · simpa [flipAt, hf] using h.1
    · by_cases hs : (A i).snd ∈ T
      · exact Or.inl ((hT _ hs i).2 rfl)
      · simpa [flipAt, hs] using h.2
  · obtain ⟨s, hsi, hsj, he⟩ := orientedConflict_iff.1 hcon
    rw [extremityAt_flipAt A q T i hsi, extremityAt_flipAt A q T j hsj] at he
    have : extremityAt (A i) (q i) s = extremityAt (A j) (q j) s := by
      split_ifs at he
      · simpa using he
      · exact he
    exact hij (extremityAt_eq_of_ncr hq hsi hsj this)

-- The varying scaffolds at which `q` uses other extremities than `q₀`.
private def diffSet (A : Fin k → AssemblyPoint S) (q₀ q : Fin k → Bool × Bool) : Finset S :=
  (varyingScaffolds A).filter fun s =>
    ∃ i, Involves s (A i) ∧ extremityAt (A i) (q i) s ≠ extremityAt (A i) (q₀ i) s

private theorem extremityAt_eq_diffSet {A : Fin k → AssemblyPoint S}
    {q₀ q : Fin k → Bool × Bool} (hq₀ : IsNonConflictingRealization A q₀)
    (hq : IsNonConflictingRealization A q) {i : Fin k} {s : S} (hs : Involves s (A i)) :
    extremityAt (A i) (q i) s =
      if s ∈ diffSet A q₀ q then !extremityAt (A i) (q₀ i) s else extremityAt (A i) (q₀ i) s := by
  split_ifs with hd
  · obtain ⟨-, j, hj, hne⟩ := mem_filter.1 hd
    have := all_or_nothing hq hq₀ hs hj hne
    revert this
    cases extremityAt (A i) (q i) s <;> cases extremityAt (A i) (q₀ i) s <;> simp
  · by_cases hv : s ∈ varyingScaffolds A
    · by_contra hne
      exact hd (mem_filter.2 ⟨hv, i, hs, hne⟩)
    · have hsc : s ∈ scaffolds A := mem_scaffolds.2 ⟨i, hs⟩
      have hnv : ¬ IsVaryingScaffold A s := fun h => hv (mem_filter.2 ⟨hsc, h⟩)
      by_contra hne
      apply hnv
      refine ⟨q, q₀, hq, hq₀, i, ?_⟩
      rw [Ne, orientationIn_eq_iff]
      exact fun h => hne (h hs)

/-- **Number of non-conflicting realizations.** If the assembly `A` has a non-conflicting
realization, then it has exactly `2 ^ |S_u(A)|` of them, where `S_u(A)` is the set of scaffolds of
`A` whose orientation varies across its non-conflicting realizations.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.1, Corollary 3. -/
theorem card_nonConflictingRealizations {A : Fin k → AssemblyPoint S}
    (h : ∃ q, IsNonConflictingRealization A q) :
    (univ.filter (IsNonConflictingRealization A)).card = 2 ^ (varyingScaffolds A).card := by
  classical
  obtain ⟨q₀, hq₀⟩ := h
  rw [← Finset.card_powerset]
  refine Finset.card_nbij' (diffSet A q₀) (flipAt A q₀) ?_ ?_ ?_ ?_
  · intro q _
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
    exact filter_subset _ _
  · intro T hT
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hT
    have hfree : ∀ s ∈ T, IsFree A s := fun s hs => isFree_of_isVarying (mem_filter.1 (hT hs)).2
    have := flipAt_isNCR hq₀ hfree
    simpa using this
  · intro q hq
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq
    funext i
    refine eq_of_extremityAt (p := A i) ?_ ?_
    · rw [extremityAt_flipAt A q₀ _ i (Or.inl rfl), extremityAt_eq_diffSet hq₀ hq (Or.inl rfl)]
    · rw [extremityAt_flipAt A q₀ _ i (Or.inr rfl), extremityAt_eq_diffSet hq₀ hq (Or.inr rfl)]
  · intro T hT
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hT
    ext s
    simp only [diffSet, mem_filter]
    constructor
    · rintro ⟨-, i, hs, hne⟩
      rw [extremityAt_flipAt A q₀ T i hs] at hne
      by_contra hsT
      simp [hsT] at hne
    · intro hsT
      refine ⟨hT hsT, ?_⟩
      obtain ⟨i, hs⟩ := mem_scaffolds.1 (mem_filter.1 (hT hsT)).1
      refine ⟨i, hs, ?_⟩
      rw [extremityAt_flipAt A q₀ T i hs]
      simp [hsT]

/-! ## The scaffold assembly graph and consistent orientations -/

/-- **Adjacency partner of an extremity.** For a realization `q` of the assembly `A`,
`partner A q e` is the other extremity of the first oriented point `(A i, q i)`, in the order of
the indices `i`, that uses the extremity `e`, and `none` when no point uses `e`: the other end of
an adjacency edge at `e` in the scaffold assembly graph `SAG(A')` of the realization.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.1. -/
def partner (A : Fin k → AssemblyPoint S) (q : Fin k → Bool × Bool) (e : Extremity S) :
    Option (Extremity S) :=
  (List.finRange k).findSome? fun i =>
    if leftEnd (A i) (q i) = e then some (rightEnd (A i) (q i))
    else if rightEnd (A i) (q i) = e then some (leftEnd (A i) (q i)) else none

/-- **Departure extremities of the walk in the scaffold assembly graph.** Starting from the
extremity `x`, `departure A q x 0 = some x`, and `departure A q x (t + 1)` follows the adjacency
edge at the current departure extremity to its partner `(s, h)` and then the scaffold edge of `s`
to the other extremity `(s, !h)`; it is `none` once no adjacency edge is left to follow.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.2. -/
def departure (A : Fin k → AssemblyPoint S) (q : Fin k → Bool × Bool) (x : Extremity S) :
    ℕ → Option (Extremity S)
  | 0 => some x
  | t + 1 => ((departure A q x t).bind (partner A q)).map fun e => (e.1, !e.2)

/-- **Arrival extremities of the walk in the scaffold assembly graph.** `arrival A q x t` is the
extremity reached through the adjacency edge at `departure A q x t`, that is,
`(departure A q x t).bind (partner A q)`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.2. -/
def arrival (A : Fin k → AssemblyPoint S) (q : Fin k → Bool × Bool) (x : Extremity S) (t : ℕ) :
    Option (Extremity S) :=
  (departure A q x t).bind (partner A q)

/-- **Consistent orientation of an oriented assembly point.** The realization `b` of the assembly
point `o` on the scaffolds `s_i = o.fst` and `s_j = o.snd` has a consistent orientation with the
realization `q` of `A` when the walk that leaves `s_i` through `leftEnd o b`, alternating
adjacency edges and scaffold edges of `SAG(A')`, enters `s_j` through `rightEnd o b`: some
`arrival A q (leftEnd o b) t` equals `some (rightEnd o b)`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.2. -/
def IsConsistentOriented (A : Fin k → AssemblyPoint S) (q : Fin k → Bool × Bool)
    (o : AssemblyPoint S) (b : Bool × Bool) : Prop :=
  ∃ t, arrival A q (leftEnd o b) t = some (rightEnd o b)

/-- **Consistent orientation of an assembly point.** The assembly point `o` has a consistent
orientation with the realization `q` of `A` when some realization `b ∈ R(o)` does.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.2. -/
def IsConsistent (A : Fin k → AssemblyPoint S) (q : Fin k → Bool × Bool) (o : AssemblyPoint S) :
    Prop :=
  ∃ b ∈ realizations o, IsConsistentOriented A q o b

variable {m : ℕ}

open Classical in
/-- **Objective of the orientation of ordered scaffolds problem.** For orientation-imposing
assembly points `O 0, …, O (m - 1)` with real weights `w`, `oosValue A O w q` is the total weight
of the points `O l` that have a consistent orientation with the realization `q` of `A`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.2, Problem 1. -/
noncomputable def oosValue (A : Fin k → AssemblyPoint S) (O : Fin m → AssemblyPoint S)
    (w : Fin m → ℝ) (q : Fin k → Bool × Bool) : ℝ :=
  ∑ l, if IsConsistent A q (O l) then w l else 0

/-- **Solution of the orientation of ordered scaffolds problem.** A solution of the OOS instance
`(A, O)` with weights `w` is a non-conflicting realization `q` of `A` whose objective
`oosValue A O w q` is at least that of every non-conflicting realization of `A`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.2, Problem 1. -/
def IsOOSSolution (A : Fin k → AssemblyPoint S) (O : Fin m → AssemblyPoint S) (w : Fin m → ℝ)
    (q : Fin k → Bool × Bool) : Prop :=
  IsNonConflictingRealization A q ∧
    ∀ q', IsNonConflictingRealization A q' → oosValue A O w q' ≤ oosValue A O w q

/-- **Contracted order graph.** `contractedOrderGraph A` is the simple graph `COG(A)` on the
scaffolds with an edge `u — v` whenever some point of `A` has the scaffolds `u` and `v`: the
order multigraph `OG(A)` with its parallel edges merged.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.1. -/
def contractedOrderGraph (A : Fin k → AssemblyPoint S) : SimpleGraph S :=
  SimpleGraph.fromRel fun u v => ∃ i, (A i).fst = u ∧ (A i).snd = v

private theorem adj_fst_snd (A : Fin k → AssemblyPoint S) (i : Fin k) :
    (contractedOrderGraph A).Adj (A i).fst (A i).snd := by
  rw [contractedOrderGraph, SimpleGraph.fromRel_adj]
  exact ⟨(A i).fst_lt_snd.ne, Or.inl ⟨i, rfl, rfl⟩⟩

private theorem reachable_of_involves (A : Fin k → AssemblyPoint S) {i : Fin k} {s : S}
    (hs : Involves s (A i)) : (contractedOrderGraph A).Reachable s (A i).fst := by
  rcases hs with rfl | rfl
  · rfl
  · exact (adj_fst_snd A i).symm.reachable

private theorem partner_spec {A : Fin k → AssemblyPoint S} {q : Fin k → Bool × Bool}
    {e f : Extremity S} (h : partner A q e = some f) :
    ∃ i, (leftEnd (A i) (q i) = e ∧ rightEnd (A i) (q i) = f) ∨
      (rightEnd (A i) (q i) = e ∧ leftEnd (A i) (q i) = f) := by
  obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some h
  refine ⟨i, ?_⟩
  split_ifs at hi with h1 h2
  · exact Or.inl ⟨h1, Option.some.inj hi⟩
  · exact Or.inr ⟨h2, Option.some.inj hi⟩

private theorem reachable_partner {A : Fin k → AssemblyPoint S} {q : Fin k → Bool × Bool}
    {e f : Extremity S} (h : partner A q e = some f) :
    (contractedOrderGraph A).Reachable e.1 f.1 := by
  obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := partner_spec h
  · exact (adj_fst_snd A i).reachable
  · exact (adj_fst_snd A i).symm.reachable

private theorem reachable_departure {A : Fin k → AssemblyPoint S} {q : Fin k → Bool × Bool}
    (x : Extremity S) : ∀ t e, departure A q x t = some e →
      (contractedOrderGraph A).Reachable x.1 e.1
  | 0, e, h => by
    simp only [departure, Option.some.injEq] at h
    subst h
    rfl
  | t + 1, e, h => by
    simp only [departure, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨f, ⟨d, hd, hf⟩, rfl⟩ := h
    have h1 := reachable_departure x t d hd
    have h2 := reachable_partner hf
    exact h1.trans h2

private theorem reachable_arrival {A : Fin k → AssemblyPoint S} {q : Fin k → Bool × Bool}
    {x : Extremity S} {t : ℕ} {f : Extremity S} (h : arrival A q x t = some f) :
    (contractedOrderGraph A).Reachable x.1 f.1 := by
  simp only [arrival, Option.bind_eq_some_iff] at h
  obtain ⟨d, hd, hf⟩ := h
  exact (reachable_departure x t d hd).trans (reachable_partner hf)

/-- **Consistent points lie in one connected component.** If the assembly point `o` has a
consistent orientation with a realization `q` of the assembly `A`, then its two scaffolds
`o.fst` and `o.snd` lie in the same connected component of the order graph of `A`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.4, Lemma 9. -/
theorem IsConsistent.reachable {A : Fin k → AssemblyPoint S} {q : Fin k → Bool × Bool}
    {o : AssemblyPoint S} (h : IsConsistent A q o) :
    (contractedOrderGraph A).Reachable o.fst o.snd := by
  obtain ⟨b, -, t, ht⟩ := h
  exact reachable_arrival ht

private theorem partner_congr {A : Fin k → AssemblyPoint S} {q q' : Fin k → Bool × Bool}
    {u : S} (h : ∀ i, (contractedOrderGraph A).Reachable u (A i).fst → q i = q' i)
    {e : Extremity S} (he : (contractedOrderGraph A).Reachable u e.1) :
    partner A q e = partner A q' e := by
  unfold partner
  congr 1
  funext i
  by_cases hr : (contractedOrderGraph A).Reachable u (A i).fst
  · rw [h i hr]
  · have h1 : ∀ c : Bool × Bool, leftEnd (A i) c ≠ e := by
      intro c hc
      apply hr
      rw [← hc] at he
      exact he
    have h2 : ∀ c : Bool × Bool, rightEnd (A i) c ≠ e := by
      intro c hc
      apply hr
      rw [← hc] at he
      exact he.trans (adj_fst_snd A i).symm.reachable
    simp [h1, h2]

/-- **Consistency depends only on the connected component.** If two realizations `q` and `q'` of
the assembly `A` agree on every point of `A` whose first scaffold lies in the connected component
of `o.fst` in the order graph of `A`, then the assembly point `o` has a consistent orientation with
`q` if and only if it has one with `q'`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019),
Section 3.4, Lemma 9 and the proof of Theorem 10. -/
theorem isConsistent_congr {A : Fin k → AssemblyPoint S} {q q' : Fin k → Bool × Bool}
    {o : AssemblyPoint S}
    (h : ∀ i, (contractedOrderGraph A).Reachable o.fst (A i).fst → q i = q' i) :
    IsConsistent A q o ↔ IsConsistent A q' o := by
  have hdep : ∀ (b : Bool × Bool) t,
      departure A q (leftEnd o b) t = departure A q' (leftEnd o b) t := by
    intro b t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [departure]
      rw [← ih]
      cases hd : departure A q (leftEnd o b) t with
      | none => rfl
      | some d =>
        simp only [Option.bind_some]
        rw [partner_congr h (reachable_departure (leftEnd o b) t d hd)]
  have harr : ∀ (b : Bool × Bool) t,
      arrival A q (leftEnd o b) t = arrival A q' (leftEnd o b) t := by
    intro b t
    simp only [arrival]
    rw [← hdep b t]
    cases hd : departure A q (leftEnd o b) t with
    | none => rfl
    | some d =>
      simp only [Option.bind_some]
      exact partner_congr h (reachable_departure (leftEnd o b) t d hd)
  simp only [IsConsistent, IsConsistentOriented, harr]

open Classical in
/-- **Objective restricted to a connected component.** For a connected component `c` of the
order graph of `A`, `componentValue A O w c q` is the total weight of the points `O l` whose
first scaffold lies in `c` and that have a consistent orientation with the realization `q`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.4, Theorem 10. -/
noncomputable def componentValue (A : Fin k → AssemblyPoint S) (O : Fin m → AssemblyPoint S)
    (w : Fin m → ℝ) (c : (contractedOrderGraph A).ConnectedComponent)
    (q : Fin k → Bool × Bool) : ℝ :=
  ∑ l ∈ univ.filter (fun l => (contractedOrderGraph A).connectedComponentMk (O l).fst = c),
    if IsConsistent A q (O l) then w l else 0

/-- **Concatenation of realizations over connected components.** Given a realization `Q c` of the
assembly `A` for every connected component `c` of its order graph, `glue A Q` takes for each point
`A i` the oriented point `Q c i` of the component `c` of `(A i).fst`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.4, Theorem 10. -/
def glue (A : Fin k → AssemblyPoint S)
    (Q : (contractedOrderGraph A).ConnectedComponent → Fin k → Bool × Bool) :
    Fin k → Bool × Bool := fun i =>
  Q ((contractedOrderGraph A).connectedComponentMk (A i).fst) i

/-- **The orientation of ordered scaffolds problem splits over connected components.** Let
`(A, O)` be an OOS instance with weights `w`. Suppose that for every connected component `c` of
the order graph of `A`, the realization `Q c` is a non-conflicting realization of `A` whose
objective restricted to `c` is at least that of every non-conflicting realization of `A`. Then
the concatenation `glue A Q` is a solution of the OOS instance `(A, O)`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.4, Theorem 10. -/
theorem isOOSSolution_glue {A : Fin k → AssemblyPoint S} {O : Fin m → AssemblyPoint S}
    {w : Fin m → ℝ} {Q : (contractedOrderGraph A).ConnectedComponent → Fin k → Bool × Bool}
    (hQ : ∀ c, IsNonConflictingRealization A (Q c) ∧
      ∀ q', IsNonConflictingRealization A q' → componentValue A O w c q' ≤
        componentValue A O w c (Q c)) :
    IsOOSSolution A O w (glue A Q) := by
  classical
  have hncr : IsNonConflictingRealization A (glue A Q) := by
    refine ⟨fun i => (hQ _).1.1 i, fun i j hij hcon => ?_⟩
    obtain ⟨s, hsi, hsj, he⟩ := orientedConflict_iff.1 hcon
    have hc : (contractedOrderGraph A).connectedComponentMk (A i).fst =
        (contractedOrderGraph A).connectedComponentMk (A j).fst :=
      SimpleGraph.ConnectedComponent.sound
        ((reachable_of_involves A hsi).symm.trans (reachable_of_involves A hsj))
    have hj : glue A Q j = Q ((contractedOrderGraph A).connectedComponentMk (A i).fst) j := by
      simp only [glue, hc]
    have hcon' : OrientedConflict (A i)
        (Q ((contractedOrderGraph A).connectedComponentMk (A i).fst) i) (A j)
        (Q ((contractedOrderGraph A).connectedComponentMk (A i).fst) j) := by
      rw [← hj]
      exact hcon
    exact (hQ _).1.2 i j hij hcon'
  have hcons : ∀ l, IsConsistent A (glue A Q) (O l) ↔
      IsConsistent A (Q ((contractedOrderGraph A).connectedComponentMk (O l).fst)) (O l) := by
    intro l
    refine isConsistent_congr fun i hi => ?_
    simp only [glue, SimpleGraph.ConnectedComponent.sound hi.symm]
  refine ⟨hncr, fun q' hq' => ?_⟩
  have hsplit : ∀ q : Fin k → Bool × Bool, oosValue A O w q =
      ∑ c ∈ univ.image (fun l => (contractedOrderGraph A).connectedComponentMk (O l).fst),
        componentValue A O w c q := by
    intro q
    unfold oosValue componentValue
    exact (Finset.sum_fiberwise_of_maps_to
      (g := fun l => (contractedOrderGraph A).connectedComponentMk (O l).fst)
      (fun l _ => mem_image_of_mem
        (fun l => (contractedOrderGraph A).connectedComponentMk (O l).fst) (mem_univ l)) _).symm
  rw [hsplit q', hsplit (glue A Q)]
  refine Finset.sum_le_sum fun c _ => ?_
  refine (hQ c).2 q' hq' |>.trans (le_of_eq ?_)
  unfold componentValue
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [mem_filter] at hl
  have := hcons l
  rw [hl.2] at this
  simp only [this]

/-! ## Linear and circular genomes -/

private theorem partner_eq_of_left {A : Fin k → AssemblyPoint S} {q : Fin k → Bool × Bool}
    (hq : IsNonConflictingRealization A q) (i : Fin k) :
    partner A q (leftEnd (A i) (q i)) = some (rightEnd (A i) (q i)) := by
  have hne : partner A q (leftEnd (A i) (q i)) ≠ none := by
    intro h
    have := List.findSome?_eq_none_iff.1 h i (List.mem_finRange i)
    simp at this
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := partner_spec hf
  · have hji : j = i := by
      by_contra hji
      exact hq.2 j i hji (Or.inl h1)
    subst hji
    rw [hf, h2]
  · have hji : j = i := by
      by_contra hji
      exact hq.2 j i hji (Or.inr (Or.inr (Or.inl h1)))
    subst hji
    exact absurd (congrArg Prod.fst h1) (A j).fst_lt_snd.ne'

private theorem partner_eq_of_right {A : Fin k → AssemblyPoint S} {q : Fin k → Bool × Bool}
    (hq : IsNonConflictingRealization A q) (i : Fin k) :
    partner A q (rightEnd (A i) (q i)) = some (leftEnd (A i) (q i)) := by
  have hne : partner A q (rightEnd (A i) (q i)) ≠ none := by
    intro h
    have := List.findSome?_eq_none_iff.1 h i (List.mem_finRange i)
    have hlr : leftEnd (A i) (q i) ≠ rightEnd (A i) (q i) := fun h' =>
      (A i).fst_lt_snd.ne (congrArg Prod.fst h')
    simp [hlr] at this
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := partner_spec hf
  · have hji : j = i := by
      by_contra hji
      exact hq.2 j i hji (Or.inr (Or.inl h1))
    subst hji
    exact absurd (congrArg Prod.fst h1) (A j).fst_lt_snd.ne
  · have hji : j = i := by
      by_contra hji
      exact hq.2 j i hji (Or.inr (Or.inr (Or.inr h1)))
    subst hji
    rw [hf, h2]

/-- **Circular genome with unknown orientations.** On the scaffolds `0, …, n + 2`, read in this
cyclic order, `circularGenome n` has the unoriented assembly point `(i, i + 1)` for
`i = 0, …, n + 1` and the unoriented point `(0, n + 2)` closing the cycle, indexed by `n + 2`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019),
Section 3.3, Lemma 7 and its proof. -/
def circularGenome (n : ℕ) (i : Fin (n + 3)) : AssemblyPoint (Fin (n + 3)) :=
  if h : i = Fin.last (n + 2) then ⟨0, Fin.last (n + 2), none, none, by simp [Fin.lt_def]⟩
  else ⟨i, i + 1, none, none, Fin.lt_add_one_iff.2 (Fin.lt_last_iff_ne_last.2 h)⟩

/-- **Realization of the circular genome from scaffold strands.** For strands
`σ : Fin (n + 3) → Bool` (`true` for the original orientation), `circularRealization n σ` orients
the point `(i, i + 1)` as `(σ i, σ (i + 1))` for `i ≤ n + 1` and the closing point `(0, n + 2)`
as `(!σ 0, !σ (n + 2))`: every scaffold has the strand `σ` in the cyclic reading order
`0, 1, …, n + 2, 0`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019),
Section 3.3, Lemma 7 and its proof. -/
def circularRealization (n : ℕ) (σ : Fin (n + 3) → Bool) (i : Fin (n + 3)) : Bool × Bool :=
  if i = Fin.last (n + 2) then (!σ 0, !σ (Fin.last (n + 2))) else (σ i, σ (i + 1))

private theorem circular_ends (n : ℕ) (σ : Fin (n + 3) → Bool) (i : Fin (n + 3)) :
    (leftEnd (circularGenome n i) (circularRealization n σ i) = (i, σ i) ∧
      rightEnd (circularGenome n i) (circularRealization n σ i) = (i + 1, !σ (i + 1))) ∨
    (leftEnd (circularGenome n i) (circularRealization n σ i) = (i + 1, !σ (i + 1)) ∧
      rightEnd (circularGenome n i) (circularRealization n σ i) = (i, σ i)) := by
  by_cases h : i = Fin.last (n + 2)
  · right
    subst h
    simp [circularGenome, circularRealization, leftEnd, rightEnd, Fin.last_add_one]
  · left
    simp [circularGenome, circularRealization, leftEnd, rightEnd, h]

private theorem circular_shared {n : ℕ} {σ : Fin (n + 3) → Bool} {i j : Fin (n + 3)}
    {e : Extremity (Fin (n + 3))} (hi : e = (i, σ i) ∨ e = (i + 1, !σ (i + 1)))
    (hj : e = (j, σ j) ∨ e = (j + 1, !σ (j + 1))) : i = j := by
  rcases hi with rfl | rfl <;> rcases hj with h | h <;> simp only [Prod.mk.injEq] at h
  · exact h.1
  · obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    simp at h2
  · obtain ⟨h1, h2⟩ := h
    rw [← h1] at h2
    simp at h2
  · exact add_right_cancel h.1

private theorem circular_left_mem (n : ℕ) (σ : Fin (n + 3) → Bool) (i : Fin (n + 3)) :
    leftEnd (circularGenome n i) (circularRealization n σ i) = (i, σ i) ∨
      leftEnd (circularGenome n i) (circularRealization n σ i) = (i + 1, !σ (i + 1)) := by
  rcases circular_ends n σ i with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

private theorem circular_right_mem (n : ℕ) (σ : Fin (n + 3) → Bool) (i : Fin (n + 3)) :
    rightEnd (circularGenome n i) (circularRealization n σ i) = (i, σ i) ∨
      rightEnd (circularGenome n i) (circularRealization n σ i) = (i + 1, !σ (i + 1)) := by
  rcases circular_ends n σ i with h | h
  · exact Or.inr h.2
  · exact Or.inl h.2

/-- **Strands give non-conflicting realizations of the circular genome.** For every choice of
strands `σ`, `circularRealization n σ` is a non-conflicting realization of `circularGenome n`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019),
Section 3.3, Lemma 7 and its proof. -/
theorem isNonConflictingRealization_circularRealization (n : ℕ) (σ : Fin (n + 3) → Bool) :
    IsNonConflictingRealization (circularGenome n) (circularRealization n σ) := by
  refine ⟨fun i => ?_, fun i j hij hcon => ?_⟩
  · rw [mem_realizations]
    unfold circularGenome
    split_ifs <;> simp
  · rcases hcon with h | h | h | h
    · exact hij (circular_shared (circular_left_mem n σ i) (h ▸ circular_left_mem n σ j))
    · exact hij (circular_shared (circular_left_mem n σ i) (h ▸ circular_right_mem n σ j))
    · exact hij (circular_shared (circular_right_mem n σ i) (h ▸ circular_left_mem n σ j))
    · exact hij (circular_shared (circular_right_mem n σ i) (h ▸ circular_right_mem n σ j))

private theorem circular_partner_right (n : ℕ) (σ : Fin (n + 3) → Bool) (i : Fin (n + 3)) :
    partner (circularGenome n) (circularRealization n σ) (i, σ i) = some (i + 1, !σ (i + 1)) := by
  have hq := isNonConflictingRealization_circularRealization n σ
  rcases circular_ends n σ i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, partner_eq_of_left hq i, h2]
  · rw [← h2, partner_eq_of_right hq i, h1]

private theorem circular_partner_left (n : ℕ) (σ : Fin (n + 3) → Bool) (j : Fin (n + 3)) :
    partner (circularGenome n) (circularRealization n σ) (j, !σ j) = some (j - 1, σ (j - 1)) := by
  have hq := isNonConflictingRealization_circularRealization n σ
  have hj : j = j - 1 + 1 := (sub_add_cancel j 1).symm
  rcases circular_ends n σ (j - 1) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hj, ← h2, partner_eq_of_right hq (j - 1), h1, ← hj]
  · rw [hj, ← h1, partner_eq_of_left hq (j - 1), h2, ← hj]

private theorem circular_departure_right (n : ℕ) (σ : Fin (n + 3) → Bool) (i : Fin (n + 3)) :
    ∀ t : ℕ, departure (circularGenome n) (circularRealization n σ) (i, σ i) t =
      some (i + t • (1 : Fin (n + 3)), σ (i + t • (1 : Fin (n + 3))))
  | 0 => by simp [departure]
  | t + 1 => by
    simp only [departure, circular_departure_right n σ i t, Option.bind_some,
      circular_partner_right, Option.map_some, Bool.not_not, succ_nsmul, add_assoc]

private theorem circular_arrival_right (n : ℕ) (σ : Fin (n + 3) → Bool) (i : Fin (n + 3))
    (t : ℕ) : arrival (circularGenome n) (circularRealization n σ) (i, σ i) t =
      some (i + t • (1 : Fin (n + 3)) + 1, !σ (i + t • (1 : Fin (n + 3)) + 1)) := by
  simp only [arrival, circular_departure_right, Option.bind_some, circular_partner_right]

private theorem circular_departure_left (n : ℕ) (σ : Fin (n + 3) → Bool) (i : Fin (n + 3)) :
    ∀ t : ℕ, departure (circularGenome n) (circularRealization n σ) (i, !σ i) t =
      some (i - t • (1 : Fin (n + 3)), !σ (i - t • (1 : Fin (n + 3))))
  | 0 => by simp [departure]
  | t + 1 => by
    simp only [departure, circular_departure_left n σ i t, Option.bind_some,
      circular_partner_left, Option.map_some, succ_nsmul, sub_add_eq_sub_sub]

private theorem circular_arrival_left (n : ℕ) (σ : Fin (n + 3) → Bool) (i : Fin (n + 3))
    (t : ℕ) : arrival (circularGenome n) (circularRealization n σ) (i, !σ i) t =
      some (i - t • (1 : Fin (n + 3)) - 1, σ (i - t • (1 : Fin (n + 3)) - 1)) := by
  simp only [arrival, circular_departure_left, Option.bind_some, circular_partner_left]

private theorem exists_nsmul_one_eq {n : ℕ} (x : Fin (n + 3)) :
    ∃ t : ℕ, t • (1 : Fin (n + 3)) = x := by
  suffices h : ∀ v : ℕ, ∀ x : Fin (n + 3), x.val = v → ∃ t : ℕ, t • (1 : Fin (n + 3)) = x from
    h _ x rfl
  intro v
  induction v with
  | zero =>
    intro x hx
    exact ⟨0, by rw [zero_nsmul]; ext; simp [hx]⟩
  | succ v ih =>
    intro x hx
    have hv : v < n + 3 := by omega
    obtain ⟨t, ht⟩ := ih ⟨v, hv⟩ rfl
    refine ⟨t + 1, ?_⟩
    rw [succ_nsmul, ht]
    ext
    rw [Fin.val_add, hx, Fin.val_one]
    exact Nat.mod_eq_of_lt (show v + 1 < n + 3 by omega)

/-- **Consistency of an oriented point with a circular genome.** For strands `σ` and a realization
`b` of an assembly point `o` on two of the scaffolds `0, …, n + 2`, `b` has a consistent
orientation with `circularRealization n σ` exactly when `σ o.fst = b.1 ↔ σ o.snd = b.2`: either
`b` agrees with the strands of both scaffolds or with neither, since the cycle can be read in
both directions.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019),
Section 3.3, Lemma 7 and its proof. -/
theorem isConsistentOriented_circular_iff (n : ℕ) (σ : Fin (n + 3) → Bool)
    (o : AssemblyPoint (Fin (n + 3))) (b : Bool × Bool) :
    IsConsistentOriented (circularGenome n) (circularRealization n σ) o b ↔
      (σ o.fst = b.1 ↔ σ o.snd = b.2) := by
  unfold IsConsistentOriented
  simp only [leftEnd, rightEnd]
  by_cases h : σ o.fst = b.1
  · rw [← h]
    simp only [circular_arrival_right, Option.some.injEq, Prod.mk.injEq, Bool.not_inj_iff,
      true_iff]
    constructor
    · rintro ⟨t, h1, h2⟩
      rw [h1] at h2
      exact h2
    · intro h2
      obtain ⟨t, ht⟩ := exists_nsmul_one_eq (o.snd - o.fst - 1)
      refine ⟨t, ?_, ?_⟩
      · rw [ht]
        abel
      · rw [ht, show o.fst + (o.snd - o.fst - 1) + 1 = o.snd by abel]
        exact h2
  · have h' : b.1 = !σ o.fst := by
      cases hb : b.1 <;> cases hs : σ o.fst <;> simp_all
    rw [h']
    simp only [circular_arrival_left, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨t, h1, h2⟩
      rw [h1] at h2
      rw [h2]
      cases σ o.fst <;> cases b.2 <;> simp
    · intro hiff
      obtain ⟨t, ht⟩ := exists_nsmul_one_eq (o.fst - o.snd - 1)
      refine ⟨t, ?_, ?_⟩
      · rw [ht]
        abel
      · rw [ht, show o.fst - (o.fst - o.snd - 1) - 1 = o.snd by abel]
        revert hiff
        cases σ o.fst <;> cases σ o.snd <;> cases b.2 <;> simp

/-- **Consistency of an assembly point with a circular genome.** For strands `σ`, an assembly
point `o` on two of the scaffolds `0, …, n + 2` has a consistent orientation with
`circularRealization n σ` exactly when `(σ o.fst, σ o.snd)` or `(!σ o.fst, !σ o.snd)` is a
realization of `o`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019),
Section 3.3, Lemma 7 and its proof. -/
theorem isConsistent_circular_iff (n : ℕ) (σ : Fin (n + 3) → Bool)
    (o : AssemblyPoint (Fin (n + 3))) :
    IsConsistent (circularGenome n) (circularRealization n σ) o ↔
      (σ o.fst, σ o.snd) ∈ realizations o ∨ (!σ o.fst, !σ o.snd) ∈ realizations o := by
  unfold IsConsistent
  simp only [isConsistentOriented_circular_iff]
  constructor
  · rintro ⟨⟨b₁, b₂⟩, hb, hiff⟩
    by_cases h : σ o.fst = b₁
    · left
      have h2 := hiff.1 h
      simp only at h h2
      rw [h, h2]
      exact hb
    · right
      have h2 : σ o.snd ≠ b₂ := fun h2 => h (hiff.2 h2)
      have e1 : (!σ o.fst) = b₁ := by
        revert h
        cases σ o.fst <;> cases b₁ <;> simp
      have e2 : (!σ o.snd) = b₂ := by
        revert h2
        cases σ o.snd <;> cases b₂ <;> simp
      rw [e1, e2]
      exact hb
  · rintro (h | h)
    · exact ⟨_, h, by simp⟩
    · exact ⟨_, h, by simp⟩

/-- **Edge constraints of the circular reduction.** For an edge list `E` on the vertices
`0, …, n + 2`, each edge `u — v` given with `u < v`, `cutPoints E l` is the oriented assembly
point `(→u, ←v)` of the `l`-th edge.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019),
Section 3.3, Lemma 7 and its proof. -/
def cutPoints {n : ℕ} (E : Fin m → {e : Fin (n + 3) × Fin (n + 3) // e.1 < e.2}) (l : Fin m) :
    AssemblyPoint (Fin (n + 3)) :=
  ⟨(E l).1.1, (E l).1.2, some true, some false, (E l).2⟩

/-- **Edge constraints are consistent exactly on cut edges.** For strands `σ`, the edge constraint
`(→u, ←v)` of the edge `u — v` has a consistent orientation with `circularRealization n σ`
exactly when `σ u ≠ σ v`, that is, when the edge crosses the cut `{x | σ x = true}`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019),
Section 3.3, Lemma 7 and its proof. -/
theorem isConsistent_cutPoints_iff {n : ℕ}
    (E : Fin m → {e : Fin (n + 3) × Fin (n + 3) // e.1 < e.2}) (σ : Fin (n + 3) → Bool)
    (l : Fin m) :
    IsConsistent (circularGenome n) (circularRealization n σ) (cutPoints E l) ↔
      σ (E l).1.1 ≠ σ (E l).1.2 := by
  rw [isConsistent_circular_iff]
  simp only [cutPoints, mem_realizations]
  cases σ (E l).1.1 <;> cases σ (E l).1.2 <;> simp

/-- **Weighted cut value of the circular reduction.** For edge weights `w` and strands `σ`, the
OOS objective of `circularRealization n σ` with the edge constraints `cutPoints E` is the total
weight of the edges `u — v` with `σ u ≠ σ v`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019),
Section 3.3, Lemma 7 and its proof. -/
theorem oosValue_circular_cutPoints {n : ℕ}
    (E : Fin m → {e : Fin (n + 3) × Fin (n + 3) // e.1 < e.2}) (w : Fin m → ℝ)
    (σ : Fin (n + 3) → Bool) :
    oosValue (circularGenome n) (cutPoints E) w (circularRealization n σ) =
      ∑ l, if σ (E l).1.1 ≠ σ (E l).1.2 then w l else 0 := by
  classical
  unfold oosValue
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : σ (E l).1.1 ≠ σ (E l).1.2
  · rw [ite_eq_left ((isConsistent_cutPoints_iff E σ l).2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((isConsistent_cutPoints_iff E σ l).1 h')), ite_eq_right h]

/-- **Non-conflicting realizations of the circular genome are strand choices.** A family `q` is a
non-conflicting realization of `circularGenome n` if and only if `q = circularRealization n σ` for
some strands `σ`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019),
Section 3.3, Lemma 7 and its proof. -/
theorem isNonConflictingRealization_circular_iff (n : ℕ) (q : Fin (n + 3) → Bool × Bool) :
    IsNonConflictingRealization (circularGenome n) q ↔ ∃ σ, q = circularRealization n σ := by
  constructor
  · intro hq
    have hl0 : (0 : Fin (n + 3)) ≠ Fin.last (n + 2) := by
      intro h
      have := congrArg Fin.val h
      simp at this
    let σ : Fin (n + 3) → Bool := fun x =>
      if x = Fin.last (n + 2) then !(q (Fin.last (n + 2))).2 else (q x).1
    have hσl : σ (Fin.last (n + 2)) = !(q (Fin.last (n + 2))).2 := by simp [σ]
    have hσ : ∀ x, x ≠ Fin.last (n + 2) → σ x = (q x).1 := fun x hx => by simp [σ, hx]
    refine ⟨σ, ?_⟩
    funext i
    unfold circularRealization
    by_cases hi : i = Fin.last (n + 2)
    · subst hi
      simp only [↓reduceIte, hσ 0 hl0, hσl, Bool.not_not]
      refine Prod.ext ?_ rfl
      have hne := hq.2 (Fin.last (n + 2)) 0 hl0.symm
      have : leftEnd (circularGenome n (Fin.last (n + 2))) (q (Fin.last (n + 2))) ≠
          leftEnd (circularGenome n 0) (q 0) := fun h => hne (Or.inl h)
      simp only [leftEnd, circularGenome, dite_eq_left, dite_eq_right hl0, ne_eq, Prod.mk.injEq,
        true_and] at this
      revert this
      cases (q (Fin.last (n + 2))).1 <;> cases (q 0).1 <;> simp
    · simp only [hi, ↓reduceIte, hσ i hi]
      refine Prod.ext rfl ?_
      by_cases hs : i + 1 = Fin.last (n + 2)
      · simp only [hs, hσl]
        have hne := hq.2 i (Fin.last (n + 2)) hi
        have : rightEnd (circularGenome n i) (q i) ≠
            rightEnd (circularGenome n (Fin.last (n + 2))) (q (Fin.last (n + 2))) :=
          fun h => hne (Or.inr (Or.inr (Or.inr h)))
        simp only [rightEnd, circularGenome, dite_eq_right hi, dite_eq_left, hs, ne_eq,
          Prod.mk.injEq, true_and] at this
        revert this
        cases (q i).2 <;> cases (q (Fin.last (n + 2))).2 <;> simp
      · simp only [hσ (i + 1) hs]
        have hii : i ≠ i + 1 := by
          intro h
          have h1 : i + 0 = i + 1 := by rw [add_zero]; exact h
          have h2 := congrArg Fin.val (add_left_cancel h1)
          simp at h2
        have hne := hq.2 i (i + 1) hii
        have : rightEnd (circularGenome n i) (q i) ≠
            leftEnd (circularGenome n (i + 1)) (q (i + 1)) :=
          fun h => hne (Or.inr (Or.inr (Or.inl h)))
        simp only [rightEnd, leftEnd, circularGenome, dite_eq_right hi, dite_eq_right hs, ne_eq,
          Prod.mk.injEq, true_and] at this
        cases h1 : (q i).2 <;> cases h2 : (q (i + 1)).1 <;> simp_all
  · rintro ⟨σ, rfl⟩
    exact isNonConflictingRealization_circularRealization n σ

/-- **Circular OOS solutions are maximum cuts.** For an edge list `E` on the vertices
`0, …, n + 2` with weights `w`, and strands `σ`, the realization `circularRealization n σ` is a
solution of the OOS instance `(circularGenome n, cutPoints E)` if and only if the cut
`{x | σ x = true}` has maximum weight: no strands `τ` give a larger total weight of edges `u — v`
with `τ u ≠ τ v`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019),
Section 3.3, Lemma 7 and its proof. -/
theorem isOOSSolution_circular_iff {n : ℕ}
    (E : Fin m → {e : Fin (n + 3) × Fin (n + 3) // e.1 < e.2}) (w : Fin m → ℝ)
    (σ : Fin (n + 3) → Bool) :
    IsOOSSolution (circularGenome n) (cutPoints E) w (circularRealization n σ) ↔
      ∀ τ : Fin (n + 3) → Bool, (∑ l, if τ (E l).1.1 ≠ τ (E l).1.2 then w l else 0) ≤
        ∑ l, if σ (E l).1.1 ≠ σ (E l).1.2 then w l else 0 := by
  unfold IsOOSSolution
  constructor
  · rintro ⟨-, h⟩ τ
    have := h (circularRealization n τ) (isNonConflictingRealization_circularRealization n τ)
    rwa [oosValue_circular_cutPoints, oosValue_circular_cutPoints] at this
  · intro h
    refine ⟨isNonConflictingRealization_circularRealization n σ, fun q' hq' => ?_⟩
    obtain ⟨τ, rfl⟩ := (isNonConflictingRealization_circular_iff n q').1 hq'
    rw [oosValue_circular_cutPoints, oosValue_circular_cutPoints]
    exact h τ

/-- **Linear genome with unknown orientations.** On the scaffolds `0, …, n`, read in this order,
`linearGenome n` has the unoriented assembly point `(i, i + 1)` for `i = 0, …, n - 1`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019),
Section 3.3, Lemma 6 and its proof. -/
def linearGenome (n : ℕ) (i : Fin n) : AssemblyPoint ℕ :=
  ⟨i, i + 1, none, none, Nat.lt_succ_self _⟩

/-- **Realization of the linear genome from scaffold strands.** For strands `σ : ℕ → Bool`
(`true` for the original orientation), `linearRealization n σ` orients the point `(i, i + 1)` as
`(σ i, σ (i + 1))`: every scaffold has the strand `σ` in the reading order `0, 1, …, n`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019),
Section 3.3, Lemma 6 and its proof. -/
def linearRealization (n : ℕ) (σ : ℕ → Bool) (i : Fin n) : Bool × Bool := (σ i, σ (i + 1))

/-- **Strands give non-conflicting realizations of the linear genome.** For every choice of
strands `σ`, `linearRealization n σ` is a non-conflicting realization of `linearGenome n`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019),
Section 3.3, Lemma 6 and its proof. -/
theorem isNonConflictingRealization_linearRealization (n : ℕ) (σ : ℕ → Bool) :
    IsNonConflictingRealization (linearGenome n) (linearRealization n σ) := by
  refine ⟨fun i => by simp [mem_realizations, linearGenome], fun i j hij hcon => hij ?_⟩
  rcases hcon with h | h | h | h <;>
    simp only [leftEnd, rightEnd, linearGenome, linearRealization, Prod.mk.injEq] at h
  · exact Fin.ext h.1
  · obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    simp at h2
  · obtain ⟨h1, h2⟩ := h
    rw [← h1] at h2
    simp at h2
  · exact Fin.ext (by omega)

private theorem linear_partner_right (n : ℕ) (σ : ℕ → Bool) (x : ℕ) :
    partner (linearGenome n) (linearRealization n σ) (x, σ x) =
      if x < n then some (x + 1, !σ (x + 1)) else none := by
  split_ifs with hx
  · exact partner_eq_of_left (isNonConflictingRealization_linearRealization n σ) ⟨x, hx⟩
  · unfold partner
    rw [List.findSome?_eq_none_iff]
    intro i _
    have h1 : leftEnd (linearGenome n i) (linearRealization n σ i) ≠ (x, σ x) := by
      simp only [leftEnd, linearGenome, ne_eq, Prod.mk.injEq, not_and]
      intro h
      omega
    have h2 : rightEnd (linearGenome n i) (linearRealization n σ i) ≠ (x, σ x) := by
      simp only [rightEnd, linearGenome, linearRealization, ne_eq, Prod.mk.injEq, not_and]
      intro h
      rw [h]
      simp
    simp [h1, h2]

private theorem linear_partner_left (n : ℕ) (σ : ℕ → Bool) (x : ℕ) :
    partner (linearGenome n) (linearRealization n σ) (x, !σ x) =
      if 0 < x ∧ x ≤ n then some (x - 1, σ (x - 1)) else none := by
  split_ifs with hx
  · have hi : x - 1 < n := by omega
    have := partner_eq_of_right (isNonConflictingRealization_linearRealization n σ) ⟨x - 1, hi⟩
    simp only [rightEnd, leftEnd, linearGenome, linearRealization,
      Nat.sub_add_cancel hx.1] at this
    exact this
  · unfold partner
    rw [List.findSome?_eq_none_iff]
    intro i _
    have h1 : leftEnd (linearGenome n i) (linearRealization n σ i) ≠ (x, !σ x) := by
      simp only [leftEnd, linearGenome, linearRealization, ne_eq, Prod.mk.injEq, not_and]
      intro h
      rw [h]
      simp
    have h2 : rightEnd (linearGenome n i) (linearRealization n σ i) ≠ (x, !σ x) := by
      simp only [rightEnd, linearGenome, ne_eq, Prod.mk.injEq, not_and]
      intro h
      omega
    simp [h1, h2]

private theorem linear_departure_right (n : ℕ) (σ : ℕ → Bool) {x : ℕ} (hx : x ≤ n) :
    ∀ t : ℕ, departure (linearGenome n) (linearRealization n σ) (x, σ x) t =
      if x + t ≤ n then some (x + t, σ (x + t)) else none
  | 0 => by simp [departure, hx]
  | t + 1 => by
    rw [departure, linear_departure_right n σ hx t]
    by_cases h : x + t ≤ n
    · rw [ite_eq_left h, Option.bind_some, linear_partner_right]
      by_cases h' : x + t < n
      · rw [ite_eq_left h', ite_eq_left (by omega)]
        simp [← add_assoc]
      · rw [ite_eq_right h', ite_eq_right (by omega)]
        rfl
    · rw [ite_eq_right h, ite_eq_right (by omega)]
      rfl

private theorem linear_arrival_right (n : ℕ) (σ : ℕ → Bool) {x : ℕ} (hx : x ≤ n) (t : ℕ) :
    arrival (linearGenome n) (linearRealization n σ) (x, σ x) t =
      if x + t < n then some (x + t + 1, !σ (x + t + 1)) else none := by
  rw [arrival, linear_departure_right n σ hx t]
  by_cases h : x + t ≤ n
  · rw [ite_eq_left h, Option.bind_some, linear_partner_right]
  · rw [ite_eq_right h, ite_eq_right (by omega)]
    rfl

private theorem linear_departure_left (n : ℕ) (σ : ℕ → Bool) {x : ℕ} (hx : x ≤ n) :
    ∀ t : ℕ, departure (linearGenome n) (linearRealization n σ) (x, !σ x) t =
      if t ≤ x then some (x - t, !σ (x - t)) else none
  | 0 => by simp [departure]
  | t + 1 => by
    rw [departure, linear_departure_left n σ hx t]
    by_cases h : t ≤ x
    · rw [ite_eq_left h, Option.bind_some, linear_partner_left]
      by_cases h' : 0 < x - t ∧ x - t ≤ n
      · rw [ite_eq_left h', ite_eq_left (by omega)]
        simp [Nat.sub_sub]
      · rw [ite_eq_right h', ite_eq_right (by omega)]
        rfl
    · rw [ite_eq_right h, ite_eq_right (by omega)]
      rfl

private theorem linear_arrival_left (n : ℕ) (σ : ℕ → Bool) {x : ℕ} (hx : x ≤ n) (t : ℕ) :
    arrival (linearGenome n) (linearRealization n σ) (x, !σ x) t =
      if t < x then some (x - t - 1, σ (x - t - 1)) else none := by
  rw [arrival, linear_departure_left n σ hx t]
  by_cases h : t ≤ x
  · rw [ite_eq_left h, Option.bind_some, linear_partner_left]
    by_cases h' : 0 < x - t ∧ x - t ≤ n
    · rw [ite_eq_left h', ite_eq_left (by omega)]
    · rw [ite_eq_right h', ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]
    rfl

/-- **Consistency of an oriented point with a linear genome.** For strands `σ` and a realization
`b` of an assembly point `o` whose scaffolds lie among `0, …, n`, `b` has a consistent
orientation with `linearRealization n σ` exactly when it agrees with the strands of both
scaffolds: `σ o.fst = b.1` and `σ o.snd = b.2`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019),
Section 3.3, Lemma 6 and its proof. -/
theorem isConsistentOriented_linear_iff (n : ℕ) (σ : ℕ → Bool) {o : AssemblyPoint ℕ}
    (ho : o.snd ≤ n) (b : Bool × Bool) :
    IsConsistentOriented (linearGenome n) (linearRealization n σ) o b ↔
      σ o.fst = b.1 ∧ σ o.snd = b.2 := by
  have hlt := o.fst_lt_snd
  unfold IsConsistentOriented
  simp only [leftEnd, rightEnd]
  by_cases h : σ o.fst = b.1
  · rw [← h]
    simp only [linear_arrival_right n σ (by omega : o.fst ≤ n), true_and]
    constructor
    · rintro ⟨t, ht⟩
      split_ifs at ht with h1
      simp only [Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨h2, h3⟩ := ht
      rw [h2] at h3
      simpa using h3
    · intro h2
      refine ⟨o.snd - o.fst - 1, ?_⟩
      rw [ite_eq_left (by omega)]
      have e : o.fst + (o.snd - o.fst - 1) + 1 = o.snd := by omega
      rw [e, h2]
  · have h' : b.1 = !σ o.fst := by
      cases hb : b.1 <;> cases hs : σ o.fst <;> simp_all
    rw [h']
    simp only [linear_arrival_left n σ (by omega : o.fst ≤ n)]
    constructor
    · rintro ⟨t, ht⟩
      split_ifs at ht with h1
      simp only [Option.some.injEq, Prod.mk.injEq] at ht
      omega
    · rintro ⟨h1, -⟩
      simp at h1

/-- **Consistency of an assembly point with a linear genome.** For strands `σ`, an assembly point
`o` whose scaffolds lie among `0, …, n` has a consistent orientation with
`linearRealization n σ` exactly when `(σ o.fst, σ o.snd)` is a realization of `o`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019),
Section 3.3, Lemma 6 and its proof. -/
theorem isConsistent_linear_iff (n : ℕ) (σ : ℕ → Bool) {o : AssemblyPoint ℕ} (ho : o.snd ≤ n) :
    IsConsistent (linearGenome n) (linearRealization n σ) o ↔
      (σ o.fst, σ o.snd) ∈ realizations o := by
  unfold IsConsistent
  simp only [isConsistentOriented_linear_iff n σ ho]
  constructor
  · rintro ⟨b, hb, h1, h2⟩
    rw [h1, h2]
    exact hb
  · intro h
    exact ⟨_, h, rfl, rfl⟩

/-- **Non-conflicting realizations of the linear genome are strand choices.** A family `q` is a
non-conflicting realization of `linearGenome n` if and only if `q = linearRealization n σ` for
some strands `σ`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019),
Section 3.3, Lemma 6 and its proof. -/
theorem isNonConflictingRealization_linear_iff (n : ℕ) (q : Fin n → Bool × Bool) :
    IsNonConflictingRealization (linearGenome n) q ↔ ∃ σ, q = linearRealization n σ := by
  constructor
  · intro hq
    refine ⟨fun x => if h : x < n then (q ⟨x, h⟩).1 else
      if h' : 0 < n then (q ⟨n - 1, by omega⟩).2 else true, ?_⟩
    funext i
    unfold linearRealization
    refine Prod.ext (by simp) ?_
    simp only
    by_cases hs : i.val + 1 < n
    · rw [dite_eq_left hs]
      have hii : i ≠ ⟨i.val + 1, hs⟩ := by
        intro h
        have := congrArg Fin.val h
        simp at this
      have hne := hq.2 i ⟨i.val + 1, hs⟩ hii
      have : rightEnd (linearGenome n i) (q i) ≠
          leftEnd (linearGenome n ⟨i.val + 1, hs⟩) (q ⟨i.val + 1, hs⟩) :=
        fun h => hne (Or.inr (Or.inr (Or.inl h)))
      simp only [rightEnd, leftEnd, linearGenome, ne_eq, Prod.mk.injEq, true_and] at this
      cases h1 : (q i).2 <;> cases h2 : (q ⟨i.val + 1, hs⟩).1 <;> simp_all
    · have hn : i.val + 1 = n := by omega
      rw [dite_eq_right hs, dite_eq_left (by omega)]
      congr 2
      ext
      simp only
      omega
  · rintro ⟨σ, rfl⟩
    exact isNonConflictingRealization_linearRealization n σ

/-- **Objective of the linear genome.** For strands `σ` and orientation-imposing points `O` whose
scaffolds lie among `0, …, n`, the OOS objective of `linearRealization n σ` is the total weight
of the points `O l` such that `(σ (O l).fst, σ (O l).snd)` is a realization of `O l`. For an
oriented point `(a, b)` on `(x, y)` this is the conjunction `σ x = a ∧ σ y = b`, a clause of
MAX 2-DNF on the strands.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019),
Section 3.3, Lemma 6 and its proof. -/
theorem oosValue_linear (n : ℕ) {O : Fin m → AssemblyPoint ℕ} (hO : ∀ l, (O l).snd ≤ n)
    (w : Fin m → ℝ) (σ : ℕ → Bool) :
    oosValue (linearGenome n) O w (linearRealization n σ) =
      ∑ l, if (σ (O l).fst, σ (O l).snd) ∈ realizations (O l) then w l else 0 := by
  classical
  unfold oosValue
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : (σ (O l).fst, σ (O l).snd) ∈ realizations (O l)
  · rw [ite_eq_left ((isConsistent_linear_iff n σ (hO l)).2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((isConsistent_linear_iff n σ (hO l)).1 h')), ite_eq_right h]

/-- **Linear OOS solutions maximize the satisfied conjunctions.** For orientation-imposing points
`O` whose scaffolds lie among `0, …, n`, with weights `w`, and strands `σ`, the realization
`linearRealization n σ` is a solution of the OOS instance `(linearGenome n, O)` if and only if no
strands `τ` give a larger total weight of points `O l` with
`(τ (O l).fst, τ (O l).snd) ∈ R(O l)`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019),
Section 3.3, Lemma 6 and its proof. -/
theorem isOOSSolution_linear_iff (n : ℕ) {O : Fin m → AssemblyPoint ℕ} (hO : ∀ l, (O l).snd ≤ n)
    (w : Fin m → ℝ) (σ : ℕ → Bool) :
    IsOOSSolution (linearGenome n) O w (linearRealization n σ) ↔
      ∀ τ : ℕ → Bool,
        (∑ l, if (τ (O l).fst, τ (O l).snd) ∈ realizations (O l) then w l else 0) ≤
          ∑ l, if (σ (O l).fst, σ (O l).snd) ∈ realizations (O l) then w l else 0 := by
  unfold IsOOSSolution
  constructor
  · rintro ⟨-, h⟩ τ
    have := h (linearRealization n τ) (isNonConflictingRealization_linearRealization n τ)
    rwa [oosValue_linear n hO, oosValue_linear n hO] at this
  · intro h
    refine ⟨isNonConflictingRealization_linearRealization n σ, ?_⟩
    intro q' hq'
    obtain ⟨τ, rfl⟩ := (isNonConflictingRealization_linear_iff n q').1 hq'
    rw [oosValue_linear n hO, oosValue_linear n hO]
    exact h τ

/-! ## Decision versions -/

/-- **Relabeled assembly point.** For a strictly increasing relabeling `f` of the scaffolds,
`p.map f hf` is the assembly point `(f p.fst, f p.snd)` with the orientations of `p`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 2. -/
def AssemblyPoint.map {T : Type*} [LinearOrder T] (f : S → T) (hf : StrictMono f)
    (p : AssemblyPoint S) : AssemblyPoint T :=
  ⟨f p.fst, f p.snd, p.fstOrient, p.sndOrient, hf p.fst_lt_snd⟩

/-- **Orientation codes.** `decodeOrientation c` reads the code `c` of an orientation: `0` for an
unknown orientation (`none`), `1` for the original orientation (`some true`) and `2` for the
reverse complement (`some false`); every other code is invalid and gives `none`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 2. -/
def decodeOrientation : ℕ → Option (Option Bool)
  | 0 => some none
  | 1 => some (some true)
  | 2 => some (some false)
  | _ => none

/-- **Encoded assembly points.** `decodePoint (i, j, a, b)` is the assembly point `(i, j)` on the
scaffolds `i` and `j`, numbered by natural numbers, with the orientations of codes `a` and `b`,
when `i < j` and both codes are valid; otherwise it is `none`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 2. -/
def decodePoint (x : ℕ × ℕ × ℕ × ℕ) : Option (AssemblyPoint ℕ) :=
  if h : x.1 < x.2.1 then
    (decodeOrientation x.2.2.1).bind fun a =>
      (decodeOrientation x.2.2.2).map fun b => ⟨x.1, x.2.1, a, b, h⟩
  else none

/-- **Encoded instances of the orientation of ordered scaffolds problem.** An instance is a list
of encoded assembly points `(i, j, a, b)` forming the assembly, a list of encoded
orientation-imposing points paired with natural-number weights, and a bound `K`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.2, Problem 1. -/
abbrev OOSInstance := List (ℕ × ℕ × ℕ × ℕ) × List ((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ

/-- **Decoding an OOS instance.** `decodeInstance (A, O, K)` decodes every point of `A` and of `O`
with `decodePoint`, keeping the weights of `O` and the bound `K`; it is `none` as soon as one
point fails to decode.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.2, Problem 1. -/
def decodeInstance (x : OOSInstance) :
    Option (List (AssemblyPoint ℕ) × List (AssemblyPoint ℕ × ℕ) × ℕ) :=
  (x.1.mapM decodePoint).bind fun As =>
    (x.2.1.mapM fun y => (decodePoint y.1).map fun p => (p, y.2)).map fun Os => (As, Os, x.2.2)

/-- **Yes-instances of the orientation of ordered scaffolds problem.** For an assembly given as a
list `As` of points, orientation-imposing points `Os` with natural-number weights, and a bound
`K`, `OOSAccepts As Os K` holds when the points of `As` are pairwise distinct, every point of `Os`
has both scaffolds in `S(As)` and a positive weight, and some non-conflicting realization of `As`
reaches the objective `K`: the total weight of the points of `Os` with a consistent orientation
is at least `K`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.2, Problem 1. -/
def OOSAccepts (As : List (AssemblyPoint ℕ)) (Os : List (AssemblyPoint ℕ × ℕ)) (K : ℕ) : Prop :=
  As.Nodup ∧
    (∀ o ∈ Os, o.1.fst ∈ scaffolds (fun i : Fin As.length => As.get i) ∧
      o.1.snd ∈ scaffolds (fun i : Fin As.length => As.get i) ∧ 0 < o.2) ∧
    ∃ q, IsNonConflictingRealization (fun i : Fin As.length => As.get i) q ∧
      (K : ℝ) ≤ oosValue (fun i : Fin As.length => As.get i)
        (fun l : Fin Os.length => (Os.get l).1) (fun l => ((Os.get l).2 : ℝ)) q

open Classical in
/-- **Decision problem of a restricted OOS problem.** For a condition `P` on decoded instances,
`oosDecWith P` accepts a bitstring exactly when it decodes, with the canonical bitstring encoding
of `OOSInstance`, to an instance whose points all decode to `As`, `Os` and the bound `K` with
`P As Os` and `OOSAccepts As Os K`; every other bitstring is rejected.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.3. -/
noncomputable def oosDecWith (P : List (AssemblyPoint ℕ) → List (AssemblyPoint ℕ × ℕ) → Prop) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := OOSInstance) x with
  | some y =>
    match decodeInstance y with
    | some (As, Os, K) => decide (P As Os ∧ OOSAccepts As Os K)
    | none => false
  | none => false

/-- **The orientation of ordered scaffolds problem as a decision problem.** `oosDec` accepts the
encoded OOS instances `(A, O, K)` with `OOSAccepts A O K`: the points of `A` are pairwise
distinct, every point of `O` has both scaffolds in `S(A)` and a positive weight, and some
non-conflicting realization of `A` reaches the objective `K`. No further condition is put on the
assembly.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.3, Theorem 8. -/
noncomputable def oosDec : MetaMathlibExt.ComplexityTheory.DecisionProblem :=
  oosDecWith fun _ _ => True

/-- **The OOS problem for linear genomes.** `oosLinearDec` is `oosDecWith` for the condition that
the assembly is the linear genome with unknown orientations, `As = List.ofFn (linearGenome n)`
for some `n`: the unoriented points `(0, 1), (1, 2), …, (n - 1, n)` in this order.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019),
Section 3.3, Lemma 6 and its proof. -/
noncomputable def oosLinearDec : MetaMathlibExt.ComplexityTheory.DecisionProblem :=
  oosDecWith fun As _ => ∃ n, As = List.ofFn (linearGenome n)

/-- **The OOS problem for circular genomes.** `oosCircularDec` is `oosDecWith` for the condition
that the assembly is the circular genome with unknown orientations on the scaffolds
`0, …, n + 2` for some `n`: the list of the points of `circularGenome n`, relabeled by `Fin.val`,
that is, `(0, 1), (1, 2), …, (n + 1, n + 2)` followed by `(0, n + 2)`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019),
Section 3.3, Lemma 7 and its proof. -/
noncomputable def oosCircularDec : MetaMathlibExt.ComplexityTheory.DecisionProblem :=
  oosDecWith fun As _ =>
    ∃ n, As = List.ofFn fun i => (circularGenome n i).map Fin.val Fin.val_strictMono

/-- **Non-branching orientation-imposing points.** The list `Os` is non-branching when its
contracted order graph `COG(Os)` has maximum degree at most `2`: every scaffold is joined by
points of `Os` to at most two other scaffolds.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.2, Problem 2. -/
def IsNonBranchingCOG (Os : List (AssemblyPoint ℕ × ℕ)) : Prop :=
  ∀ s, ((contractedOrderGraph fun l : Fin Os.length => (Os.get l).1).neighborSet s).ncard ≤ 2

/-- **The non-branching OOS problem as a decision problem.** `noosDec` is `oosDecWith` for the
condition that the orientation-imposing points are non-branching, `IsNonBranchingCOG Os`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.5, Theorem 14. -/
noncomputable def noosDec : MetaMathlibExt.ComplexityTheory.DecisionProblem :=
  oosDecWith fun _ Os => IsNonBranchingCOG Os

end Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation
