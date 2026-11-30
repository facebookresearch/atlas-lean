/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Combinatorics.MinimumDegree.Round

/-!
# Matching-based compression through several levels

A vertex label denotes its fiber of original reactions. The next labeling identifies
exactly the selected pairs; arcs between distinct blocks are inherited from original arcs.
One-level optima can be summed on these actual inputs, not on the inputs of a different
compression path. This distinction matters in Theorem 1 of Ay, Dang and Kahveci (2012).
-/

@[expose] public section

namespace Cslib.Combinatorics.MinimumDegree

open SimpleGraph MathlibExt.Combinatorics.Matching

universe u
variable {A V W : Type u}

/-- Directed adjacency between different blocks, witnessed by an original arc. -/
def blockArc (E : A → A → Prop) (f : A → V) (x y : V) : Prop :=
  x ≠ y ∧ ∃ i j, f i = x ∧ f j = y ∧ E i j

/-- The underlying undirected graph of the current blocks. -/
def neighbors (E : A → A → Prop) (f : A → V) : SimpleGraph V := .fromRel (blockArc E f)

/-- Edges for which both arc directions occur, possibly witnessed by different reactions. -/
def bidirected (E : A → A → Prop) (f : A → V) : SimpleGraph V :=
  .fromRel fun x y => blockArc E f x y ∧ blockArc E f y x

/-- On a directed network the score really is residual in-degree plus out-degree.
An edge in both directions counts twice. -/
theorem arcDegree_eq_in_add_out [Finite V] (E : A → A → Prop) (f : A → V) (x : V) :
    arcDegree (bidirected E f) (neighbors E f) x =
      {y | blockArc E f y x}.ncard + {y | blockArc E f x y}.ncard := by
  let I := {y | blockArc E f y x}
  let O := {y | blockArc E f x y}
  have hu : (neighbors E f).neighborSet x = I ∪ O := by
    ext y
    change (x ≠ y ∧ (blockArc E f x y ∨ blockArc E f y x)) ↔ _
    change _ ↔ blockArc E f y x ∨ blockArc E f x y
    exact ⟨fun h => h.2.symm, fun h => ⟨h.elim (fun a => a.1.symm) And.left, h.symm⟩⟩
  have hi : (neighbors E f ⊓ bidirected E f).neighborSet x = I ∩ O := by
    ext y
    change ((_ ∧ _) ∧ (x ≠ y ∧ ((_ ∧ _) ∨ (_ ∧ _)))) ↔ blockArc E f y x ∧ blockArc E f x y
    exact ⟨fun h => h.2.2.elim And.symm id, fun h => ⟨⟨h.2.1, .inl h.2⟩, h.2.1, .inr h⟩⟩
  rw [arcDegree, hu, hi, Set.ncard_union_add_ncard_inter]

/-- A compression history from singleton reactions. A level records a completed MDS round
and a surjective relabeling whose only nonsingleton fibers are the edges of that round. -/
inductive History (E : A → A → Prop) : ℕ → {V : Type u} → (A → V) → Type (u + 1) where
  | start : History E 0 id
  | level {c V W} {f : A → V} (prev : History E c f)
      (r : Round (bidirected E f) (neighbors E f)) (q : V → W) (onto : Function.Surjective q)
      (pairs : ∀ x y, q x = q y ↔ x = y ∨ r.selected.Adj x y) : History E (c + 1) (q ∘ f)

namespace History

variable {E : A → A → Prop} {c : ℕ} {f : A → V}

/-- Every current block is the label of an original reaction, so no fiber is empty. -/
theorem onto (h : History E c f) : Function.Surjective f := by
  induction h with
  | start => exact Function.surjective_id
  | level _ _ _ hq _ ih => exact hq.comp ih

/-- Merging disjoint pairs once per level doubles the maximum possible fiber size at most. -/
theorem block_size [Finite A] (h : History E c f) (v : V) :
    1 ≤ (f ⁻¹' {v}).ncard ∧ (f ⁻¹' {v}).ncard ≤ 2 ^ c := by
  constructor
  · obtain ⟨a, ha⟩ := h.onto v
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨a, ha⟩
  induction h with
  | start => simp
  | @level c U W g prev r q hq pairs ih =>
    obtain ⟨x, rfl⟩ := hq v
    by_cases hx : x ∈ r.selected.verts
    · obtain ⟨y, hxy, _⟩ := r.isMatching hx
      have sub : (q ∘ g) ⁻¹' {q x} ⊆ g ⁻¹' {x} ∪ g ⁻¹' {y} := by
        intro a ha
        change q (g a) = q x at ha
        exact ((pairs x (g a)).1 ha.symm).imp Eq.symm (fun H => r.isMatching.eq_of_adj_left H hxy)
      have hle := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le ..)
      rw [pow_succ]; have := ih x; have := ih y; omega
    · have sub : (q ∘ g) ⁻¹' {q x} ⊆ g ⁻¹' {x} := by
        intro a ha
        exact ((pairs (g a) x).1 ha).resolve_right fun H => hx H.snd_mem
      have hle := (Set.ncard_le_ncard sub).trans (ih x)
      rw [pow_succ]; omega

/-- The equivalence relation whose classes are singletons or a selected pair. -/
def pairSetoid {D G : SimpleGraph V} (r : Round D G) : Setoid V where
  r x y := x = y ∨ r.selected.Adj x y
  iseqv := ⟨fun _ => .inl rfl, fun h => h.imp Eq.symm r.selected.adj_symm, by
    rintro x y z (rfl | hxy) hyz
    · exact hyz
    rcases hyz with rfl | hyz
    · exact .inr hxy
    · exact .inl (r.isMatching.eq_of_adj_left (r.selected.adj_symm hxy) hyz)⟩

/-- The canonical next level, with the actual quotient by the selected pairs as new labels. -/
def next (h : History E c f) (r : Round (bidirected E f) (neighbors E f)) :
    History E (c + 1) (Quotient.mk (pairSetoid r) ∘ f) :=
  h.level r _ Quotient.mk_surjective (fun _ _ => Quotient.eq)

/-- A history exists for any prescribed number of levels, including edgeless networks. -/
theorem exists_history [Finite A] (E : A → A → Prop) (c : ℕ) :
    ∃ (V : Type u) (f : A → V), Nonempty (History E c f) := by
  induction c with
  | zero => exact ⟨_, _, ⟨start⟩⟩
  | succ c ih =>
    obtain ⟨V, f, ⟨h⟩⟩ := ih
    have : Finite V := Finite.of_surjective f h.onto
    obtain ⟨r⟩ := Round.exists_round (bidirected E f) (neighbors E f)
    exact ⟨_, _, ⟨h.next r⟩⟩

/-- Total number of pairs chosen along this history. -/
def merges : {c : ℕ} → {V : Type u} → {f : A → V} → History E c f → ℕ
  | _, _, _, .start => 0
  | _, _, _, .level prev r _ _ _ => prev.merges + r.merges

/-- Every merge removes exactly one block over the entire history. -/
theorem card_add_merges [Finite A] (h : History E c f) : Nat.card V + h.merges = Nat.card A := by
  induction h with
  | start => simp [merges]
  | @level c U W g prev r q hq pairs ih =>
    have : Finite U := Finite.of_surjective g prev.onto
    have : Finite W := Finite.of_surjective q hq
    have hc := r.card_eq_card_add_merges q hq pairs
    simp only [merges]
    omega

/-- Total number of picks without a degree-one candidate in the residual finite input
at that pick. An empty round contributes zero. -/
noncomputable def noLeaf : {c : ℕ} → {V : Type u} → {f : A → V} → History E c f → ℕ
  | _, _, _, .start => 0
  | _, _, _, .level prev r _ _ _ => prev.noLeaf + r.noLeaf

/-- Sum of the maximum matching sizes on the inputs actually visited. This is *not*
the maximum number of merges over all alternative histories. -/
noncomputable def levelOpt [Finite A] :
    {c : ℕ} → {V : Type u} → {f : A → V} → History E c f → ℕ
  | _, _, _, .start => 0
  | _, _, _, .level (f := g) prev _ _ _ _ =>
    letI := Finite.of_surjective g prev.onto
    prev.levelOpt + matchingOpt (neighbors E g)

/-- Summing the one-level estimates along the same contraction path. -/
theorem levelOpt_le [Finite A] (h : History E c f) :
    h.levelOpt ≤ min (2 * h.merges) (h.merges + h.noLeaf) := by
  induction h with
  | start => rfl
  | @level c U W g prev r q hq pairs ih =>
    have : Finite U := Finite.of_surjective g prev.onto
    have hr := r.opt_le
    simp only [levelOpt, merges, noLeaf]
    omega

end History
end Cslib.Combinatorics.MinimumDegree
