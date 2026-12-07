/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.IMP.SeparationLogic

/-!
# Symbolic heaps with list segments

Use the existing IMP stack, finite heap, empty heap and separating conjunction. The value
zero denotes null and is not an allocatable location. The assertions below do not describe
commands or a decision procedure for entailment.

Source: J. Berdine, C. Calcagno and P. W. O'Hearn, *A decidable fragment of separation logic*,
FSTTCS 2004, §2 and Table 1, as cited by the ATLAS article on symbolic heaps with list segments.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.SymbolicHeaps

open Cslib.IMP

/-- An expression is null or a stack variable, represented by its natural-number index. -/
inductive Expr where
  | nil
  | var (x : Nat)

/-- Evaluate null to zero and a variable to its value in the stack. -/
def Expr.eval (s : State) : Expr → Nat
  | .nil => 0
  | .var x => s x

/-- A pure atom compares the values of two expressions in the stack. -/
inductive PureAtom where
  | eq (a b : Expr)
  | ne (a b : Expr)

/-- Equality and disequality of expression values, independently of the current heap. -/
def PureAtom.HoldsAt (s : State) : PureAtom → Prop
  | .eq a b => a.eval s = b.eval s
  | .ne a b => a.eval s ≠ b.eval s

/-- A points-to cell allocates exactly the one non-null address `a`, containing the value `b`.
The stored value is allowed to be null. -/
def cell (a b : Nat) : HAssertion :=
  fun s h => a ≠ 0 ∧ HAssertion.pointsTo a b s h

/-- The exact-length list segment from `a` to `b`. Length zero requires equal endpoints and an
empty heap. For a successor length, `a` differs from `b` and is non-null: a singleton cell at
`a` stores some next value `c`, and a disjoint heap contains the shorter segment from `c` to
`b`. The whole heap is exactly the union of these parts. Source: Berdine et al., §2, Table 1. -/
def listSegmentLength : Nat → Nat → Nat → HAssertion
  | 0, a, b => fun s h => a = b ∧ HAssertion.emp s h
  | n + 1, a, b => fun s h =>
      a ≠ b ∧ ∃ c, HAssertion.star (cell a c) (listSegmentLength n c b) s h

/-- A list segment holds if an exact-length segment holds for some finite length. Its final
value can be null or a non-null address not allocated within this segment. -/
def listSegment (a b : Nat) : HAssertion :=
  fun s h => ∃ n, listSegmentLength n a b s h

/-- Starting at `a`, consecutive addresses of a path are linked by heap lookups. The list gives
successors, not the starting address; its last value need not be allocated. -/
def FollowsFrom (heap : Heap) : Nat → List Nat → Prop
  | _, [] => True
  | a, b :: rest => heap.lookup a = some b ∧ FollowsFrom heap b rest

private theorem followsFrom_mono {small big : Heap}
    (incl : ∀ u v : Nat, small.lookup u = some v → big.lookup u = some v)
    (trace : List Nat) {a : Nat} (ht : FollowsFrom small a trace) :
    FollowsFrom big a trace := by
  induction trace generalizing a with
  | nil => trivial
  | cons b trace ih => exact ⟨incl a b ht.1, ih (a := b) ht.2⟩

/-- An exact-length segment has a path from its start to its end, of the given length in edges.
The path has no repeated vertex, and its vertices are exactly the allocated addresses and the
unallocated end. This follows from the endpoint guard and separation, not from a global
assumption of acyclicity on heaps. -/
theorem listSegmentLength_path {n a b : Nat} {s : State} {heap : Heap}
    (hs : listSegmentLength n a b s heap) :
    ∃ trace : List Nat, trace.length = n ∧ trace.foldl (fun _ v => v) a = b ∧
      (a :: trace).Nodup ∧ FollowsFrom heap a trace ∧
      (∀ v, v ∈ a :: trace ↔ v ∈ heap ∨ v = b) ∧ b ∉ heap := by
  induction n generalizing a heap with
  | zero =>
    change a = b ∧ heap = ∅ at hs
    rcases hs with ⟨rfl, rfl⟩
    exact ⟨[], rfl, rfl, by simp, trivial, by simp, Finmap.notMem_empty⟩
  | succ n ih =>
    change a ≠ b ∧ ∃ c, HAssertion.star (cell a c) (listSegmentLength n c b) s heap at hs
    obtain ⟨hab, c, hstar⟩ := hs
    obtain ⟨h₁, h₂, hd, heq, hcell, hrest⟩ := HAssertion.star_def.mp hstar
    have hsingleton : h₁ = Finmap.singleton a c := hcell.2
    subst h₁
    subst heap
    obtain ⟨trace, hlen, hend, hnd, hf, hmem, hnot⟩ := ih (a := c) (heap := h₂) hrest
    have ha : a ∈ (Finmap.singleton a c : Heap) := by simp [Finmap.mem_singleton]
    have hat : a ∉ h₂ := hd a ha
    have han : a ∉ c :: trace := fun hw => ((hmem a).1 hw).elim hat hab
    refine ⟨c :: trace, by simp [hlen], hend, List.nodup_cons.mpr ⟨han, hnd⟩, ?_, ?_, ?_⟩
    · have hfirst : (Finmap.singleton a c ∪ h₂).lookup a = some c := by
        rw [Finmap.lookup_union_left ha, Finmap.lookup_singleton_eq]
      refine ⟨hfirst, followsFrom_mono ?_ trace hf⟩
      intro u v huv
      have hu : u ∈ h₂ := Finmap.mem_of_lookup_eq_some huv
      rw [Finmap.lookup_union_right (hd.symm u hu)]
      exact huv
    · intro v
      calc
        v ∈ a :: c :: trace ↔ v = a ∨ v ∈ c :: trace := List.mem_cons
        _ ↔ v = a ∨ (v ∈ h₂ ∨ v = b) := or_congr Iff.rfl (hmem v)
        _ ↔ v ∈ Finmap.singleton a c ∪ h₂ ∨ v = b := by
          rw [Finmap.mem_union, Finmap.mem_singleton, or_assoc]
    · simp [Finmap.mem_union, Finmap.mem_singleton, Ne.symm hab, hnot]

/-- The end of a list segment, even if non-null, is not allocated in its heap footprint. -/
theorem listSegment_end_not_allocated {a b : Nat} {s : State} {heap : Heap}
    (hs : listSegment a b s heap) : b ∉ heap := by
  obtain ⟨_, hn⟩ := hs
  obtain ⟨_, _, _, _, _, _, hnot⟩ := listSegmentLength_path hn
  exact hnot

/-- A spatial atom is a points-to assertion or a finite list-segment assertion. -/
inductive SpatialAtom where
  | pointsTo (a b : Expr)
  | segment (a b : Expr)

/-- Interpret a spatial atom over the whole heap given to it, using the expression values in
its stack. -/
def SpatialAtom.denote : SpatialAtom → HAssertion
  | .pointsTo a b => fun s h => cell (a.eval s) (b.eval s) s h
  | .segment a b => fun s h => listSegment (a.eval s) (b.eval s) s h

/-- The spatial list is a separating conjunction. Its empty list denotes the empty heap,
not an assertion that holds of arbitrary heaps. -/
def spatialDenote : List SpatialAtom → HAssertion
  | [] => HAssertion.emp
  | a :: rest => HAssertion.star a.denote (spatialDenote rest)

/-- A symbolic heap pairs a conjunction of pure atoms with a separating conjunction of spatial
atoms. The stack checks the pure atoms; the spatial atoms describe the entire finite heap.
Source: Berdine et al., *A decidable fragment of separation logic*, §2 and Table 1. -/
structure SymbolicHeap where
  pure : List PureAtom
  spatial : List SpatialAtom

/-- A symbolic heap holds if all its pure atoms hold in the stack and its spatial part holds
on the finite heap, whose domain excludes the null location. Pure tests do not consume cells. -/
def SymbolicHeap.denote (P : SymbolicHeap) : HAssertion :=
  fun s h => (∀ a ∈ P.pure, a.HoldsAt s) ∧ 0 ∉ h ∧ spatialDenote P.spatial s h

/-- Entailment is valid if every stack and heap satisfying the antecedent also satisfies the
consequent, on the same stack and heap. This predicate does not decide entailment. -/
def ValidEntailment (P Q : SymbolicHeap) : Prop :=
  HAssertion.Entails P.denote Q.denote

end Cslib.SymbolicHeaps
