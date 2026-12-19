/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.IsogenyVolcano
import Mathlib.Tactic

/-!
# Distance to the floor in an isogeny volcano

Directions are individual incident edges, so two parallel edges need not have different
endpoints. Below the surface there is exactly one incoming direction from the parent.
-/

namespace MathlibExt.NumberTheory
open Finset
noncomputable section
variable {ℓ : ℕ} (C : IsogenyVolcano ℓ)
private abbrev lev (v : C.V) : ℕ := C.level v
/-- An outgoing edge with its multiplicity index, including loops. -/
public abbrev VolcanoDirection (v : C.V) := Σ w : C.V, Fin (C.graph.edgeMult v w)
private lemma step (v : C.V) (e : VolcanoDirection C v) : C.graph.Adj v e.1 :=
  lt_of_le_of_lt (Nat.zero_le _) e.2.isLt
private lemma cardDir (v : C.V) (P : C.V → Prop) [DecidablePred P] :
    Fintype.card {e : VolcanoDirection C v // P e.1} = C.graph.degreeOn v P := by
  let eqv : {e : VolcanoDirection C v // P e.1} ≃ (Σ w : {w // P w}, Fin (C.graph.edgeMult v w)) :=
    ⟨fun e ↦ ⟨⟨e.1.1,e.2⟩,e.1.2⟩,fun e ↦ ⟨⟨e.1,e.2⟩,e.1.2⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩
  rw [Fintype.card_congr eqv,Fintype.card_sigma]; simp only [Fintype.card_fin,Multigraph.degreeOn]
  simpa using (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := P) (C.graph.edgeMult v))
private lemma bad (v : C.V) : Fintype.card {e : VolcanoDirection C v //
    ¬ lev C v + 1 = lev C e.1} ≤ 2 := by
  rw [cardDir C v (fun w ↦ ¬ lev C v+1=lev C w)]; by_cases h : lev C v = 0
  · have s : C.level v = ⟨0,Nat.zero_lt_succ _⟩ := Fin.ext h
    rw [C.graph.degreeOn_congr v (Q := fun w ↦ C.level w = ⟨0,Nat.zero_lt_succ _⟩) (by
      intro w hw; have := C.edges_between_levels v w hw
      rw [Fin.ext_iff]; dsimp [lev] at *; omega), C.surface_regular v s]
    exact C.surfaceDegree_le
  · rw [C.graph.degreeOn_congr v (Q := fun w ↦ (C.level w : ℕ)+1 = C.level v) (by
      intro w hw; have := C.edges_between_levels v w hw; dsimp [lev] at *; omega),
      C.unique_parent v (Nat.pos_of_ne_zero h)]; decide
private lemma floorDeg (v : C.V) : C.graph.degree v ≤ 2 ↔ lev C v = C.depth := by
  constructor
  · intro h; by_contra e; have u := (C.level v).isLt
    have deg := C.degree_eq v (by dsimp [lev] at e; omega); have p := C.prime.two_le; omega
  · intro h; have eq : C.graph.degree v = C.graph.degreeOn v (fun w ↦ ¬ lev C v+1 = lev C w) := by
      change (∑ w, _) = ∑ w ∈ Finset.univ.filter _, _
      congr 1; symm; apply Finset.filter_true_of_mem; intro w _; have := (C.level w).isLt
      dsimp [lev] at *; omega
    rw [eq,← cardDir]; exact bad C v
private lemma cont {u v w : C.V} (hu : C.graph.Adj u v) (hd : lev C u + 1 = lev C v)
    (hw : C.graph.Adj v w) (ne : w ≠ u) : lev C v+1=lev C w := by
  have h := C.edges_between_levels v w hw
  by_contra hn
  have asc : lev C w+1=lev C v := by dsimp [lev] at *; omega
  have hp := C.unique_parent v (by dsimp [lev] at hd; omega)
  let S := Finset.univ.filter (fun x ↦ lev C x+1=lev C v)
  have incl : {u,w} ⊆ S := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl|h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩
    · obtain rfl := Finset.mem_singleton.mp h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,asc⟩
  have le := Finset.sum_le_sum_of_subset_of_nonneg incl
    (fun i _ _ ↦ Nat.zero_le (C.graph.edgeMult v i))
  rw [Finset.sum_pair ne.symm] at le; change (∑ x ∈ S, C.graph.edgeMult v x)=1 at hp
  have rev := (C.graph.adj_comm u v).mp hu; change 0 < _ at rev hw; omega

/-- **Three initial edge directions certify the shortest distance to an isogeny volcano's floor.**
Degree detects the floor. At least one of any three distinct incident edges descends. Once
a nonbacktracking path descends it must keep descending; each step increases the level by
one, while no path can increase it faster. The shortest distance to the floor is the depth minus the
level.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2017, Lecture 23,
Lemma 23.13, p. 7 and the shortest-path argument on p. 8,
<https://math.mit.edu/classes/18.783/2017/LectureNotes23.pdf>.
This is the deterministic multigraph argument, not a construction of the isogeny graph. -/
public theorem isogeny_volcano_floor_distance_by_three_directions (v : C.V) :
    (C.graph.degree v ≤ 2 ↔ C.isFloor v) ∧
    (∀ (e : Fin 3 → VolcanoDirection C v), Function.Injective e →
      ∃ j, C.IsDescendingEdge v (e j).1) ∧
    (∀ u w x, C.IsDescendingEdge u w → C.graph.Adj w x → x ≠ u → C.IsDescendingEdge w x) ∧
    (∀ (p : ℕ → C.V) (n : ℕ), p 0 = v → (∀ i < n, C.graph.Adj (p i) (p (i+1))) →
      C.isFloor (p n) → C.depth - (C.level v : ℕ) ≤ n) ∧
    ∃ p : ℕ → C.V, p 0=v ∧ C.isFloor (p (C.depth-(C.level v : ℕ))) ∧
      ∀ i < C.depth-(C.level v : ℕ), C.IsDescendingEdge (p i) (p (i+1)) := by
  classical
  refine ⟨(floorDeg C v).trans (by simp [IsogenyVolcano.isFloor,Fin.ext_iff,lev]),?_,?_,?_,?_⟩
  · intro e inj; by_contra! hn
    let f (j : Fin 3) : {a : VolcanoDirection C v // ¬ lev C v+1=lev C a.1} :=
      ⟨e j,fun h ↦ hn j ⟨step C v (e j),h⟩⟩
    have le := Fintype.card_le_of_injective f (fun _ _ h ↦ inj (congrArg Subtype.val h))
    have b := bad C v; simp only [Fintype.card_fin] at le; omega
  · intro u w x h hw ne; exact ⟨hw,cont C h.1 h.2 hw ne⟩
  · intro p n start adj floor
    have bound (i) (hi : i ≤ n) : lev C (p i) ≤ lev C v + i := by
      induction i with
      | zero => simp [start]
      | succ i ih =>
        have h := C.edges_between_levels _ _ (adj i (by omega)); have u := ih (by omega)
        dsimp [lev] at *; omega
    have le := bound n le_rfl; have eq := congrArg Fin.val floor; dsimp [lev] at *; omega
  · have next (w : C.V) (h : lev C w < C.depth) : ∃ x, C.IsDescendingEdge w x := by
      by_contra! hn
      have deg := C.degree_eq w h; have bad' := bad C w;
      rw [cardDir C w (fun x ↦ ¬ lev C w+1=lev C x)] at bad'
      have eq : C.graph.degreeOn w (fun x ↦ ¬ lev C w+1=lev C x) = C.graph.degree w := by
        unfold Multigraph.degreeOn Multigraph.degree
        apply Finset.sum_subset (Finset.filter_subset ..); intro i _ hi
        by_contra nz
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e ↦ hn i ⟨Nat.pos_of_ne_zero nz,e⟩⟩)
      rw [eq,deg] at bad'; have := C.prime.two_le; omega
    let f (w : C.V) := if h : lev C w<C.depth then (next w h).choose else w
    let p := fun i : ℕ ↦ f^[i] v
    have nextStep (i : ℕ) : p (i+1)=f (p i) := Function.iterate_succ_apply' ..
    have level (i : ℕ) (hi : i ≤ C.depth-lev C v) : lev C (p i)=lev C v+i := by
      induction i with
      | zero => simp [p]
      | succ i ih =>
        have h := ih (by omega); have lt : lev C (p i)<C.depth := by omega
        rw [nextStep]; dsimp [f]; rw [dite_eq_left lt]; have := (next _ lt).choose_spec.2
        dsimp [lev] at *; omega
    refine ⟨p,rfl,Fin.ext ?_,?_⟩
    · have := level _ le_rfl; have bound := (C.level v).isLt; dsimp [lev] at *; omega
    · intro i hi; change i < C.depth - lev C v at hi
      have := level i (by omega); have lt : lev C (p i)<C.depth := by omega
      rw [nextStep]; dsimp [f]; rw [dite_eq_left lt]; exact (next _ lt).choose_spec

end
end MathlibExt.NumberTheory
