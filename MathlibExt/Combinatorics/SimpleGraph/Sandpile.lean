/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sandpile configurations and graphical parking functions

On a finite loopless edge-indexed multigraph with a fixed sink, degree complement takes
recurrent configurations to graphical parking functions and strongly recurrent configurations
to prime graphical parking functions. Both correspondences are bijections. Recurrence is
defined by stability and the absence of forbidden subconfigurations. The equivalence with
dynamical recurrence (Theorem 1.7 of Selig–Zhu) is outside the scope of this file.

The strongly recurrent case is Theorem 2.11. In the decomposition argument, the union of
the forbidden subconfigurations after the sink-edge subtraction provides the maximal forbidden
subconfiguration. Connectedness is needed for the constant-one parking function theorem.

The definitions and proofs are promoted from this repository's FormalizedPapers
formalization of Thomas Selig and Haoyue Zhu's *Prime graphical parking functions and strongly
recurrent configurations of the Abelian sandpile model* (arXiv:2506.23237v1).
-/

@[expose] public section

namespace SimpleGraph.EdgeIndexedMultigraph

open Finset

namespace Sandpile

/-- The vertices distinct from the sink `s`. -/
abbrev NonSink {V : Type*} (s : V) : Type _ := {v : V // v ≠ s}

end Sandpile

open Sandpile (NonSink)

/-- The number of indexed edges with endpoints `u` and `v`. -/
def edgeMultiplicity {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (u v : V) : ℕ :=
  (univ.filter fun e => M.ends e = s(u, v)).card

/-- Edge multiplicity counts the finite set of edges with the given endpoint pair. -/
theorem edgeMultiplicity_eq_card {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (u v : V) :
    M.edgeMultiplicity u v = (univ.filter fun e => M.ends e = s(u, v)).card := rfl

/-- Swapping the endpoints preserves edge multiplicity. -/
theorem edgeMultiplicity_comm {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (u v : V) : M.edgeMultiplicity u v = M.edgeMultiplicity v u := by
  simp only [edgeMultiplicity, Sym2.eq_swap]

/-- The edge multiplicity on the diagonal is zero because the multigraph is loopless. -/
@[simp]
theorem edgeMultiplicity_self {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (v : V) : M.edgeMultiplicity v v = 0 := by
  simp only [edgeMultiplicity, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun e _ => M.loopless e v

/-- Two vertices are adjacent in the underlying graph exactly when there is at least one
indexed edge between them. -/
theorem edgeMultiplicity_pos_iff_adj {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (u v : V) :
    0 < M.edgeMultiplicity u v ↔ M.underlying.Adj u v := by
  rw [edgeMultiplicity_eq_card, Finset.card_pos, M.underlying_adj]
  simp [Finset.Nonempty]

/-- The degree of `v` into the set `A` of non-sink vertices, counting parallel edges. -/
def degreeWithin {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (A : Finset (NonSink s)) (v : NonSink s) : ℕ :=
  ∑ w ∈ A, M.edgeMultiplicity v.1 w.1

/-- The degree into a set sums the edge multiplicities from the given vertex to that set. -/
theorem degreeWithin_eq_sum {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (A : Finset (NonSink s)) (v : NonSink s) :
    M.degreeWithin s A v = ∑ w ∈ A, M.edgeMultiplicity v.1 w.1 := rfl

/-- The degree of `v` towards the sink and the vertices of `A \ S`. -/
def degreeOutside {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (A S : Finset (NonSink s)) (v : NonSink s) : ℕ :=
  M.edgeMultiplicity v.1 s + M.degreeWithin s (A \ S) v

/-- The degree towards the complement counts edges to the sink and to `A \ S`. -/
theorem degreeOutside_eq {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (A S : Finset (NonSink s)) (v : NonSink s) :
    M.degreeOutside s A S v = M.edgeMultiplicity v.1 s + M.degreeWithin s (A \ S) v := rfl

/-- A parking function on the multigraph induced by `A` together with the sink has positive
values on `A`. Every nonempty subset `S` of `A` has a vertex whose value is at most its degree
towards the complement of `S` in that induced graph. -/
def IsParkingOn {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (A : Finset (NonSink s)) (p : NonSink s → ℤ) : Prop :=
  (∀ v ∈ A, 0 < p v) ∧
    ∀ S : Finset (NonSink s), S.Nonempty → S ⊆ A →
      ∃ v ∈ S, p v ≤ (M.degreeOutside s A S v : ℤ)

/-- The positivity and subset inequalities characterizing parking on an induced multigraph. -/
theorem isParkingOn_iff {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (A : Finset (NonSink s)) (p : NonSink s → ℤ) :
    M.IsParkingOn s A p ↔ (∀ v ∈ A, 0 < p v) ∧
      ∀ S : Finset (NonSink s), S.Nonempty → S ⊆ A →
        ∃ v ∈ S, p v ≤ (M.degreeOutside s A S v : ℤ) := Iff.rfl

namespace Sandpile

/-- A sandpile configuration is stable if each value is strictly less than its vertex degree. -/
def IsStable {V E : Type*} (M : EdgeIndexedMultigraph V E) (s : V) (c : NonSink s → ℤ) : Prop :=
  ∀ v, c v < (M.degree v.1 : ℤ)

/-- Stability is the pointwise strict degree bound. -/
theorem isStable_iff {V E : Type*} (M : EdgeIndexedMultigraph V E) (s : V) (c : NonSink s → ℤ) :
    IsStable M s c ↔ ∀ v, c v < (M.degree v.1 : ℤ) := Iff.rfl

/-- A nonempty set of non-sink vertices is forbidden for `c` if each vertex in the set has
strictly more incident edges into the set than its configuration value. -/
def IsForbidden {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (c : NonSink s → ℤ) (F : Finset (NonSink s)) : Prop :=
  F.Nonempty ∧ ∀ v ∈ F, c v < (M.degreeWithin s F v : ℤ)

/-- A set is forbidden exactly when it is nonempty and satisfies the strict internal degree bounds. -/
theorem isForbidden_iff {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (c : NonSink s → ℤ) (F : Finset (NonSink s)) :
    IsForbidden M s c F ↔ F.Nonempty ∧ ∀ v ∈ F, c v < (M.degreeWithin s F v : ℤ) := Iff.rfl

/-- Recurrence in the forbidden-subconfiguration sense is stability with no forbidden set.
This is the criterion in Theorem 1.7(2) of Selig–Zhu. -/
def IsRecurrent {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (c : NonSink s → ℤ) : Prop :=
  IsStable M s c ∧ ∀ F : Finset (NonSink s), ¬IsForbidden M s c F

/-- A maximal vertex has an edge to the sink and its value reaches the degree discounting
the edges to the sink. -/
def IsMaximalVertex {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (c : NonSink s → ℤ) (v : NonSink s) : Prop :=
  0 < M.edgeMultiplicity v.1 s ∧ (M.degree v.1 : ℤ) - M.edgeMultiplicity v.1 s ≤ c v

/-- A maximal vertex has positive sink multiplicity and satisfies the discounted degree bound. -/
theorem isMaximalVertex_iff {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (c : NonSink s → ℤ) (v : NonSink s) :
    IsMaximalVertex M s c v ↔
      0 < M.edgeMultiplicity v.1 s ∧ (M.degree v.1 : ℤ) - M.edgeMultiplicity v.1 s ≤ c v :=
  Iff.rfl

/-- Subtract the number of sink edges at each vertex other than `v`, leaving `v` unchanged. -/
def subSinkEdgesExcept {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (c : NonSink s → ℤ) (v : NonSink s) : NonSink s → ℤ :=
  fun w => if w = v then c w else c w - M.edgeMultiplicity w.1 s

/-- Sink-edge subtraction leaves the excepted vertex unchanged. -/
@[simp]
theorem subSinkEdgesExcept_same {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (c : NonSink s → ℤ) (v : NonSink s) :
    subSinkEdgesExcept M s c v v = c v := by
  simp [subSinkEdgesExcept]

/-- At any other vertex, sink-edge subtraction deducts its sink multiplicity. -/
theorem subSinkEdgesExcept_ne {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (c : NonSink s → ℤ) {v w : NonSink s} (h : w ≠ v) :
    subSinkEdgesExcept M s c v w = c w - M.edgeMultiplicity w.1 s := by
  simp [subSinkEdgesExcept, h]

/-- A configuration is strongly recurrent if it is recurrent and remains recurrent after
sink-edge subtraction except at any one maximal vertex. -/
def IsStronglyRecurrent {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (c : NonSink s → ℤ) : Prop :=
  IsRecurrent M s c ∧ ∀ v, IsMaximalVertex M s c v → IsRecurrent M s (subSinkEdgesExcept M s c v)

/-- Strong recurrence amounts to recurrence before and after each prescribed subtraction. -/
theorem isStronglyRecurrent_iff {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (c : NonSink s → ℤ) :
    IsStronglyRecurrent M s c ↔ IsRecurrent M s c ∧
      ∀ v, IsMaximalVertex M s c v → IsRecurrent M s (subSinkEdgesExcept M s c v) := Iff.rfl

end Sandpile

open Sandpile

/-- A graphical parking function on the full multigraph with sink `s`. -/
def IsParking {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (p : NonSink s → ℤ) : Prop := M.IsParkingOn s univ p

/-- Parking on the full graph is parking on the set of all non-sink vertices. -/
theorem isParking_iff {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V)
    (p : NonSink s → ℤ) : M.IsParking s p ↔ M.IsParkingOn s univ p := Iff.rfl

/-- A graphical parking function is prime if no ordered partition into two nonempty parts
`A, B` has parking on `A` as written and parking on `B` after subtracting degrees into `A`. -/
def IsPrimeParking {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (p : NonSink s → ℤ) : Prop :=
  M.IsParking s p ∧ ¬∃ A B : Finset (NonSink s),
    (A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = univ) ∧
      M.IsParkingOn s A p ∧ M.IsParkingOn s B (fun v => p v - M.degreeWithin s A v)

/-- Prime parking excludes an ordered partition satisfying the two induced parking conditions. -/
theorem isPrimeParking_iff {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (p : NonSink s → ℤ) :
    M.IsPrimeParking s p ↔ M.IsParking s p ∧ ¬∃ A B : Finset (NonSink s),
      (A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = univ) ∧
        M.IsParkingOn s A p ∧ M.IsParkingOn s B (fun v => p v - M.degreeWithin s A v) := Iff.rfl

/-- Subtract each value from its vertex degree. This uses the finite sum of multiplicities
to compute the degree. -/
def degreeComplement {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (f : NonSink s → ℤ) : NonSink s → ℤ :=
  fun v => (M.edgeMultiplicity v.1 s + M.degreeWithin s univ v : ℕ) - f v

/-- The vertex degree counts edges to the sink and edges to all non-sink vertices. -/
theorem degree_eq_sink_add_degreeWithin {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (v : NonSink s) :
    M.degree v.1 = M.edgeMultiplicity v.1 s + M.degreeWithin s univ v := by
  classical
  rw [degree_eq_ncard_inc, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  let fiber (w : V) := univ.filter fun e => M.ends e = s(v.1, w)
  have h : (Set.toFinite {e | M.Inc v.1 e}).toFinset = univ.biUnion fiber := by
    ext e
    simpa [fiber, Inc, Finset.mem_biUnion, Set.Finite.mem_toFinset] using
      (Sym2.mem_iff_exists (x := v.1) (z := M.ends e))
  rw [h, Finset.card_biUnion, Fintype.sum_eq_add_sum_subtype_ne _ s]
  · rfl
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun e ha hb => hab ?_
    have he := (Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2
    rcases Sym2.eq_iff.mp he with h₁ | h₂
    · exact h₁.2
    · exact h₂.2.trans h₂.1

/-- Degree complement is pointwise subtraction from the multigraph's vertex degree. -/
theorem degreeComplement_apply {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (f : NonSink s → ℤ) (v : NonSink s) :
    M.degreeComplement s f v = (M.degree v.1 : ℤ) - f v := by
  rw [degree_eq_sink_add_degreeWithin]
  rfl

private abbrev IsOrderedPartition {V : Type*} [Fintype V] [DecidableEq V] (s : V) (A B : Finset (NonSink s)) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = univ

private abbrev IsDecomposableWRT {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (p : NonSink s → ℤ) (A B : Finset (NonSink s)) : Prop :=
  M.IsParkingOn s A p ∧ M.IsParkingOn s B (fun v => p v - M.degreeWithin s A v)

/-- The degree into a set is monotone with respect to inclusion. -/
theorem degreeWithin_mono {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) {A B : Finset (NonSink s)} (h : A ⊆ B) (v : NonSink s) :
    degreeWithin M s A v ≤ degreeWithin M s B v :=
  Finset.sum_le_sum_of_subset_of_nonneg h (by simp)

/-- The degree into a disjoint union is the sum of the degrees into its parts. -/
theorem degreeWithin_union {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) {A B : Finset (NonSink s)} (h : Disjoint A B) (v : NonSink s) :
    degreeWithin M s (A ∪ B) v = degreeWithin M s A v + degreeWithin M s B v := by
  simp only [degreeWithin, Finset.sum_union h]

/-- The degree into a set splits into the degree into a subset and the degree into its
complement within the set. -/
theorem degreeWithin_split {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) {A S : Finset (NonSink s)} (hSA : S ⊆ A) (v : NonSink s) :
    degreeWithin M s A v = degreeWithin M s S v + degreeWithin M s (A \ S) v := by
  rw [← degreeWithin_union M s Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSA]

/-- The degree into the empty set is zero. -/
theorem degreeWithin_empty {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (v : NonSink s) : degreeWithin M s ∅ v = 0 := by
  simp [degreeWithin]

/-- The vertex degree splits into edges towards the chosen non-sink set and edges towards its
complement, including the sink. -/
theorem degree_eq_degreeWithin_add_degreeOutside {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (S : Finset (NonSink s)) (v : NonSink s) :
    M.degree v.1 = degreeWithin M s S v + degreeOutside M s univ S v := by
  rw [degree_eq_sink_add_degreeWithin, degreeOutside, degreeWithin_split M s (Finset.subset_univ S)]
  omega

/-- For a disjoint partition of the non-sink vertices, the vertex degree is the sum of the sink
multiplicity and the degree into each part. -/
theorem degree_eq_sink_add_degrees_of_partition {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) {A B : Finset (NonSink s)} (hU : A ∪ B = univ)
    (hD : Disjoint A B) (v : NonSink s) :
    M.degree v.1 = M.edgeMultiplicity v.1 s + degreeWithin M s A v + degreeWithin M s B v := by
  rw [degree_eq_sink_add_degreeWithin, ← hU, degreeWithin_union M s hD]
  omega

/-- Taking degree complement twice gives the original function. -/
theorem degreeComplement_degreeComplement {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (f : NonSink s → ℤ) :
    degreeComplement M s (degreeComplement M s f) = f := by
  funext v
  simp [degreeComplement_apply]

/-- A configuration is recurrent when it is stable and every nonempty set of non-sink vertices
contains a vertex whose chip count is at least its degree into that set. -/
theorem Sandpile.isRecurrent_iff {V E : Type*} [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (c : NonSink s → ℤ) :
    IsRecurrent M s c ↔
      IsStable M s c ∧ ∀ F : Finset (NonSink s), F.Nonempty → ∃ v ∈ F, (degreeWithin M s F v : ℤ) ≤ c v := by
  unfold IsRecurrent IsForbidden
  constructor
  · rintro ⟨hs, hF⟩
    refine ⟨hs, fun F hne => ?_⟩
    by_contra h
    push Not at h
    exact hF F ⟨hne, h⟩
  · rintro ⟨hs, hF⟩
    refine ⟨hs, fun F ⟨hne, hlt⟩ => ?_⟩
    obtain ⟨v, hv, hle⟩ := hF F hne
    exact absurd (hlt v hv) (not_lt.mpr hle)

/-- A configuration satisfies the forbidden-subconfiguration criterion for recurrence exactly
when its degree complement is a graphical parking function (Postnikov–Shapiro duality,
Theorem 1.9 in Selig–Zhu). -/
theorem isRecurrent_iff_isParking_degreeComplement {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (c : NonSink s → ℤ) :
    IsRecurrent M s c ↔ IsParking M s (degreeComplement M s c) := by
  rw [isRecurrent_iff]
  unfold IsParking IsParkingOn Sandpile.IsStable
  simp only [degreeComplement_apply]
  constructor
  · rintro ⟨hs, hb⟩
    refine ⟨fun v _ => sub_pos.mpr (hs v), fun S hS _ => ?_⟩
    obtain ⟨v, hv, hle⟩ := hb S hS
    refine ⟨v, hv, ?_⟩
    have := degree_eq_degreeWithin_add_degreeOutside M s S v
    push_cast [this]
    omega
  · rintro ⟨hpos, hp⟩
    refine ⟨fun v => sub_pos.mp (hpos v (Finset.mem_univ v)), fun F hF => ?_⟩
    obtain ⟨v, hv, hle⟩ := hp F hF (Finset.subset_univ F)
    refine ⟨v, hv, ?_⟩
    have := degree_eq_degreeWithin_add_degreeOutside M s F v
    push_cast [this] at hle
    omega

/-- Degree complement bijects recurrent configurations and graphical parking functions
(Postnikov–Shapiro duality, Theorem 1.9 in Selig–Zhu). Recurrence uses the forbidden-subconfiguration
criterion. -/
theorem bijOn_recurrent_parking {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) :
    Set.BijOn (degreeComplement M s) {c | IsRecurrent M s c} {p | IsParking M s p} := by
  refine ⟨fun c hc => (isRecurrent_iff_isParking_degreeComplement M s c).mp hc, ?_, ?_⟩
  · intro c₁ _ c₂ _ h
    rw [← degreeComplement_degreeComplement M s c₁, h, degreeComplement_degreeComplement]
  · intro p hp
    refine ⟨degreeComplement M s p, ?_, degreeComplement_degreeComplement M s p⟩
    change IsRecurrent M s (degreeComplement M s p)
    rw [isRecurrent_iff_isParking_degreeComplement, degreeComplement_degreeComplement]
    exact hp

/-- Every vertex of a recurrent sandpile configuration has a nonnegative chip count. -/
theorem Sandpile.IsRecurrent.nonneg {V E : Type*} [Fintype E] [DecidableEq V]
    {M : EdgeIndexedMultigraph V E} {s : V} {c : NonSink s → ℤ} (hc : IsRecurrent M s c) (v : NonSink s) :
    0 ≤ c v := by
  obtain ⟨w, hw, hle⟩ := ((isRecurrent_iff M s c).mp hc).2 {v} (Finset.singleton_nonempty v)
  rw [Finset.mem_singleton] at hw
  subst hw
  have h0 : degreeWithin M s {w} w = 0 := by simp [degreeWithin, edgeMultiplicity_self]
  rw [h0] at hle
  exact_mod_cast hle

/-- The value of a graphical parking function at a vertex is bounded by its vertex degree. -/
theorem IsParking.le_degree {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {M : EdgeIndexedMultigraph V E} {s : V} {p : NonSink s → ℤ} (hp : IsParking M s p) (v : NonSink s) :
    p v ≤ M.degree v.1 := by
  obtain ⟨w, hw, hle⟩ := hp.2 {v} (Finset.singleton_nonempty v) (Finset.subset_univ _)
  rw [Finset.mem_singleton] at hw
  subst hw
  have h0 : degreeOutside M s univ {w} w = M.degree w.1 := by
    have := degree_eq_degreeWithin_add_degreeOutside M s {w} w
    have h1 : degreeWithin M s {w} w = 0 := by simp [degreeWithin, edgeMultiplicity_self]
    omega
  rwa [h0] at hle

/-- Along a path from a vertex satisfying `P` to one that does not, some edge leaves `P`. -/
private lemma exists_edge_of_reflTransGen {V : Type*} {R : V → V → Prop} {P : V → Prop} {a b : V}
    (h : Relation.ReflTransGen R a b) (ha : P a) (hb : ¬P b) :
    ∃ x y, R x y ∧ P x ∧ ¬P y := by
  induction h with
  | refl => exact absurd ha hb
  | @tail y z _ hyz ih =>
    by_cases hy : P y
    · exact ⟨y, z, hyz, hy, hb⟩
    · exact ih hy

/-- The constant function `1` is a graphical parking function when the underlying graph
is connected. -/
theorem isParking_one {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (hconn : M.underlying.Connected) : IsParking M s (fun _ => 1) := by
  refine ⟨fun _ _ => one_pos, fun S hS _ => ?_⟩
  obtain ⟨u, hu⟩ := hS
  let P : V → Prop := fun x => ∀ h : x ≠ s, (⟨x, h⟩ : NonSink s) ∉ S
  have hs : P s := fun h => absurd rfl h
  have hu' : ¬P u.1 := fun h => h u.2 hu
  have hreach := hconn.preconnected s u.1
  rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_edge_of_reflTransGen hreach hs hu'
  have hys : y ≠ s := fun h => hy (fun h' => absurd h h')
  have hyS : (⟨y, hys⟩ : NonSink s) ∈ S := by
    by_contra h
    exact hy (fun h' => by simpa using h)
  refine ⟨⟨y, hys⟩, hyS, ?_⟩
  have hpos : 0 < M.edgeMultiplicity y x := (edgeMultiplicity_pos_iff_adj M y x).mpr hxy.symm
  have key : 1 ≤ degreeOutside M s univ S ⟨y, hys⟩ := by
    change 1 ≤ M.edgeMultiplicity y s + ∑ w ∈ univ \ S, M.edgeMultiplicity y w.1
    by_cases hxs : x = s
    · subst x
      have : 1 ≤ M.edgeMultiplicity y s := hpos
      omega
    · have hxS : (⟨x, hxs⟩ : NonSink s) ∈ univ \ S := by simpa using hx hxs
      have := Finset.single_le_sum (f := fun w : NonSink s => M.edgeMultiplicity y w.1)
        (fun _ _ => Nat.zero_le _) hxS
      have hx' : M.edgeMultiplicity y (⟨x, hxs⟩ : NonSink s).1 = M.edgeMultiplicity y x := rfl
      omega
  change (1 : ℤ) ≤ _
  exact_mod_cast key

/-- If `p ∈ PF`, `(A, B)` is an ordered partition, and `p - deg^A` is positive on `B`,
then `p^B` is a `G^B`-parking function (one direction of Proposition 2.4). -/
private lemma parking_remainder {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (p : NonSink s → ℤ) {A B : Finset (NonSink s)}
    (hpart : IsOrderedPartition s A B) (hp : IsParking M s p)
    (hpositive : ∀ v ∈ B, 0 < p v - (degreeWithin M s A v : ℤ)) :
    IsParkingOn M s B (fun v => p v - (degreeWithin M s A v : ℤ)) := by
  refine ⟨hpositive, fun S hS hSB => ?_⟩
  obtain ⟨v, hvS, hv⟩ := hp.2 S hS (Finset.subset_univ S)
  refine ⟨v, hvS, ?_⟩
  have hdecomp : univ \ S = A ∪ (B \ S) := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hwS
      have hwU : w ∈ A ∪ B := by rw [hpart.2.2.2]; exact Finset.mem_univ w
      rcases Finset.mem_union.mp hwU with hwA | hwB
      · exact Or.inl hwA
      · exact Or.inr ⟨hwB, hwS⟩
    · rintro (hwA | hwB)
      · exact fun hwS => Finset.disjoint_left.mp hpart.2.2.1 hwA (hSB hwS)
      · exact hwB.2
  have hdisj : Disjoint A (B \ S) := hpart.2.2.1.mono_right Finset.sdiff_subset
  have hdeg := degreeWithin_union M s hdisj v
  rw [← hdecomp] at hdeg
  simp only [degreeOutside] at hv ⊢
  push_cast [hdeg] at hv ⊢
  omega

/-- A recurrent `c` whose complement `deg - c` is decomposable is not strongly recurrent. -/
private lemma not_stronglyRecurrent_of_decomposable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (c : NonSink s → ℤ)
    {A B : Finset (NonSink s)} (hpart : IsOrderedPartition s A B)
    (hdec : IsDecomposableWRT M s (degreeComplement M s c) A B) :
    ¬IsStronglyRecurrent M s c := by
  rintro ⟨_, hstrong⟩
  obtain ⟨hpA, hpB⟩ := hdec
  obtain ⟨v, hvA, hvbound⟩ := hpA.2 A hpart.1 (Finset.Subset.refl A)
  have hout : degreeOutside M s A A v = M.edgeMultiplicity v.1 s := by
    simp [degreeOutside, degreeWithin_empty]
  rw [hout] at hvbound
  have hvpos := hpA.1 v hvA
  have hvmax : IsMaximalVertex M s c v := by
    simp only [degreeComplement_apply] at hvpos hvbound
    exact ⟨by exact_mod_cast (show (0 : ℤ) < M.edgeMultiplicity v.1 s by omega), by omega⟩
  obtain ⟨w, hwB, hwgood⟩ :=
    ((isRecurrent_iff M s _).mp (hstrong v hvmax)).2 B hpart.2.1
  have hwpos := hpB.1 w hwB
  have hwne : w ≠ v := fun h => Finset.disjoint_left.mp hpart.2.2.1 (h ▸ hvA) hwB
  have htotal := degree_eq_sink_add_degrees_of_partition M s hpart.2.2.2 hpart.2.2.1 w
  simp only [subSinkEdgesExcept, hwne, ite_false] at hwgood
  simp only [degreeComplement_apply] at hwpos
  push_cast [htotal] at hwpos
  omega

/-- If `c` is recurrent but not strongly recurrent, then `deg - c` is decomposable. -/
private lemma decomposable_of_not_stronglyRecurrent {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (c : NonSink s → ℤ)
    (hc : IsRecurrent M s c) (hns : ¬IsStronglyRecurrent M s c) :
    ∃ A B, IsOrderedPartition s A B ∧ IsDecomposableWRT M s (degreeComplement M s c) A B := by
  classical
  have hfailure : ∃ v, IsMaximalVertex M s c v ∧ ¬IsRecurrent M s (subSinkEdgesExcept M s c v) := by
    by_contra h
    push Not at h
    exact hns ⟨hc, h⟩
  obtain ⟨v, hvmax, hvnot⟩ := hfailure
  set d := subSinkEdgesExcept M s c v with hd
  have hdle : ∀ w, d w ≤ c w := by
    intro w
    simp only [hd, subSinkEdgesExcept]
    split_ifs
    · exact le_rfl
    · have : (0 : ℤ) ≤ M.edgeMultiplicity w.1 s := by
        exact_mod_cast Nat.zero_le (M.edgeMultiplicity w.1 s)
      omega
  have hdstable : IsStable M s d := fun w => lt_of_le_of_lt (hdle w) (hc.1 w)
  -- `d` has a forbidden subconfiguration; let `F` be the union of all of them.
  have hbadexists : ∃ F : Finset (NonSink s), IsForbidden M s d F := by
    by_contra h
    push Not at h
    exact hvnot ⟨hdstable, h⟩
  let F : Finset (NonSink s) := univ.filter fun w => ∃ S, IsForbidden M s d S ∧ w ∈ S
  have hFcontains {S : Finset (NonSink s)} (hS : IsForbidden M s d S) : S ⊆ F := by
    intro w hw
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨S, hS, hw⟩
  obtain ⟨F₀, hF₀⟩ := hbadexists
  have hFne : F.Nonempty := hF₀.1.mono (hFcontains hF₀)
  have hFbad : ∀ w ∈ F, d w < (degreeWithin M s F w : ℤ) := by
    intro w hw
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨S, hS, hwS⟩ := hw
    have hmono : (degreeWithin M s S w : ℤ) ≤ degreeWithin M s F w := by
      exact_mod_cast degreeWithin_mono M s (hFcontains hS) w
    exact lt_of_lt_of_le (hS.2 w hwS) hmono
  have hvnotF : v ∉ F := by
    intro hvF
    have hvbad := hFbad v hvF
    have hdv : d v = c v := by simp [hd]
    rw [hdv] at hvbad
    have hmono : (degreeWithin M s F v : ℤ) ≤ degreeWithin M s univ v := by
      exact_mod_cast degreeWithin_mono M s (Finset.subset_univ F) v
    have hmax := hvmax.2
    rw [degree_eq_sink_add_degreeWithin] at hmax
    push_cast at hmax
    omega
  let A : Finset (NonSink s) := univ \ F
  have hvA : v ∈ A := by simp [A, hvnotF]
  have hAFdisj : Disjoint A F := Finset.sdiff_disjoint
  have hAFuniv : A ∪ F = univ := by
    ext w
    simp [A]
  have hpart : IsOrderedPartition s A F := ⟨⟨v, hvA⟩, hFne, hAFdisj, hAFuniv⟩
  have hp : IsParking M s (degreeComplement M s c) :=
    (isRecurrent_iff_isParking_degreeComplement M s c).mp hc
  have hpA : IsParkingOn M s A (degreeComplement M s c) := by
    refine ⟨fun w _ => hp.1 w (Finset.mem_univ w), fun S hSne hSA => ?_⟩
    have hSFdisj : Disjoint S F := hAFdisj.mono_left hSA
    -- `F ∪ S` strictly contains `F`, so it is not forbidden for `d`.
    have hFSnotbad : ¬IsForbidden M s d (F ∪ S) := by
      intro hbad
      obtain ⟨w, hwS⟩ := hSne
      exact Finset.disjoint_left.mp hSFdisj hwS (hFcontains hbad (Finset.mem_union_right F hwS))
    have hFSne : (F ∪ S).Nonempty := hFne.mono Finset.subset_union_left
    simp only [IsForbidden, not_and, not_forall, not_lt] at hFSnotbad
    obtain ⟨w, hwFS, hwgood⟩ := hFSnotbad hFSne
    have hwS : w ∈ S := by
      rcases Finset.mem_union.mp hwFS with hwF | hwS
      · have hmono : (degreeWithin M s F w : ℤ) ≤ degreeWithin M s (F ∪ S) w := by
          exact_mod_cast degreeWithin_mono M s Finset.subset_union_left w
        exact absurd (lt_of_lt_of_le (hFbad w hwF) hmono) (not_lt.mpr hwgood)
      · exact hwS
    refine ⟨w, hwS, ?_⟩
    have hdegFS := degreeWithin_union M s hSFdisj.symm w
    have htotal := degree_eq_sink_add_degrees_of_partition M s hAFuniv hAFdisj w
    have hAparts := degreeWithin_split M s hSA w
    have hdw := hdle w
    simp only [degreeComplement_apply, degreeOutside]
    push_cast [hdegFS] at hwgood
    push_cast [htotal, hAparts]
    omega
  have hqpositive : ∀ w ∈ F, 0 < degreeComplement M s c w - (degreeWithin M s A w : ℤ) := by
    intro w hwF
    have hwbad := hFbad w hwF
    have hwne : w ≠ v := fun h => hvnotF (h ▸ hwF)
    have hdw : d w = c w - (M.edgeMultiplicity w.1 s : ℤ) := by simp [hd, subSinkEdgesExcept, hwne]
    rw [hdw] at hwbad
    have htotal := degree_eq_sink_add_degrees_of_partition M s hAFuniv hAFdisj w
    simp only [degreeComplement_apply]
    push_cast [htotal]
    omega
  exact ⟨A, F, hpart, hpA, parking_remainder M s (degreeComplement M s c) hpart hp hqpositive⟩

/-- A configuration is strongly recurrent exactly when its degree complement is a prime
graphical parking function. -/
theorem isStronglyRecurrent_iff_isPrimeParking_degreeComplement {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) (c : NonSink s → ℤ) :
    IsStronglyRecurrent M s c ↔ IsPrimeParking M s (degreeComplement M s c) := by
  constructor
  · intro hc
    refine ⟨(isRecurrent_iff_isParking_degreeComplement M s c).mp hc.1, ?_⟩
    rintro ⟨A, B, hpart, hdec⟩
    exact not_stronglyRecurrent_of_decomposable M s c hpart hdec hc
  · intro hp
    have hc : IsRecurrent M s c := (isRecurrent_iff_isParking_degreeComplement M s c).mpr hp.1
    by_contra hns
    exact hp.2 (decomposable_of_not_stronglyRecurrent M s c hc hns)

/-- Degree complement bijects strongly recurrent configurations and prime graphical parking
functions on a finite loopless multigraph with a sink (Selig–Zhu, Theorem 2.11).
Recurrence is taken in the forbidden-subconfiguration sense. -/
theorem bijOn_stronglyRecurrent_primeParking {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (s : V) :
    Set.BijOn (degreeComplement M s) {c | IsStronglyRecurrent M s c} {p | IsPrimeParking M s p} := by
  refine ⟨fun c hc => (isStronglyRecurrent_iff_isPrimeParking_degreeComplement M s c).mp hc, ?_, ?_⟩
  · intro c₁ _ c₂ _ h
    rw [← degreeComplement_degreeComplement M s c₁, h, degreeComplement_degreeComplement]
  · intro p hp
    refine ⟨degreeComplement M s p, ?_, degreeComplement_degreeComplement M s p⟩
    change IsStronglyRecurrent M s (degreeComplement M s p)
    rw [isStronglyRecurrent_iff_isPrimeParking_degreeComplement, degreeComplement_degreeComplement]
    exact hp

end SimpleGraph.EdgeIndexedMultigraph
