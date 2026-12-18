/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.ReadabilityBounds
import all MathlibExt.Combinatorics.Digraph.ReadabilityBoundsBipReadabilityLeStrictP4NumberOfIsC4Free

/-!
# Readability of trees

In a forest every edge separates its two ends. When inserting a maximum-weight edge
we can therefore give the old labels on its two sides disjoint alphabets. This allows
us to concatenate the endpoint labels even in the equality case of the non-strict `P₄` rule.
-/

namespace MathlibExt.Combinatorics.Digraph.OverlapReadability

universe u

private def Separates {S P : Type*} (R : S → P → Prop) : Prop :=
  ∀ u v, R u v → ∃ (a : S → Bool) (b : P → Bool), a u = true ∧ b v = false ∧
    ∀ s p, R s p → ¬ (s = u ∧ p = v) → a s = b p

private theorem separates_tree {S P : Type*} {R : S → P → Prop} (h : (bipGraph R).IsTree) :
    Separates R := by
  classical
  intro u v huv
  let G := bipGraph R
  have adj {s : S} {p : P} (he : R s p) : G.Adj (.inl s) (.inr p) :=
    (SimpleGraph.fromRel_adj _ _ _).mpr ⟨Sum.inl_ne_inr, .inl he⟩
  let H := G.deleteEdges {s(Sum.inl u, Sum.inr v)}
  have notReach : ¬ H.Reachable (.inl u) (.inr v) := SimpleGraph.isBridge_iff.mp
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp h.isAcyclic (adj huv))
  refine ⟨fun s => decide (H.Reachable (.inl u) (.inl s)),
    fun p => decide (H.Reachable (.inl u) (.inr p)), by simp, by simp [notReach], ?_⟩
  intro s p he ne
  have e : H.Adj (.inl s) (.inr p) := SimpleGraph.deleteEdges_adj.mpr ⟨adj he, by simpa using ne⟩
  have same : H.Reachable (.inl u) (.inl s) ↔ H.Reachable (.inl u) (.inr p) :=
    ⟨fun path => path.trans e.reachable, fun path => path.trans e.symm.reachable⟩
  simp only [same]

private def tag {α : Type*} (c : Bool) (X : List α) := X.map (Prod.mk c)

private theorem project_tags {α : Type*} {c d : Bool} {X Y : List α} {i : ℕ}
    (h : OverlapsBy (tag c X) (tag d Y) i) : OverlapsBy X Y i := by
  have eqn := congrArg (List.map Prod.snd) h.2.2.2
  refine ⟨h.pos, by simpa [tag] using h.le_left, by simpa [tag] using h.le_right, ?_⟩
  simpa [tag, ← List.map_drop, ← List.map_take, List.map_map, Function.comp_def] using eqn

private theorem take_count {α : Type*} (c : Bool) (X : List α) (i : ℕ) :
    ((tag c X).take i).countP Prod.fst = if c then min i X.length else 0 := by
  cases c <;> simp [tag, ← List.map_take, List.countP_map, Function.comp_def]

private theorem drop_count {α : Type*} (c : Bool) (X : List α) (i : ℕ) :
    ((tag c X).drop i).countP Prod.fst = if c then X.length - i else 0 := by
  cases c <;> simp [tag, ← List.map_drop, List.countP_map, Function.comp_def]

private def seam {α : Type*} (X Y : List α) := tag false Y ++ tag true X

private theorem seam_left {α : Type*} {X Y Z : List α} {c : Bool} {i : ℕ}
    (hx : 0 < X.length) (h : OverlapsBy (seam X Y) (tag c Z) i) : OverlapsBy X Z i := by
  have e := congrArg (List.countP Prod.fst) h.2.2.2
  simp only [seam, List.drop_append, List.countP_append, drop_count, take_count,
    Bool.false_eq_true, ite_false, ite_true, zero_add, List.length_append] at e
  have hi := h.le_left; have hz := h.le_right
  simp only [seam, tag, List.length_append, List.length_map] at hi hz e
  have hshort : i ≤ X.length := by cases c <;> simp_all <;> omega
  exact project_tags ((overlaps_left_short (by simpa [tag] using hshort)).mp h)

private theorem seam_right {α : Type*} {X Y Z : List α} {c : Bool} {i : ℕ}
    (hy : 0 < Y.length) (h : OverlapsBy (tag c Z) (seam X Y) i) : OverlapsBy Z Y i := by
  have e := congrArg (List.countP Prod.fst) h.2.2.2
  simp only [seam, List.take_append, List.countP_append, drop_count, take_count,
    Bool.false_eq_true, ite_false, ite_true, zero_add] at e
  have hi := h.le_right; have hz := h.le_left
  simp only [seam, tag, List.length_append, List.length_map] at hi hz e
  have hshort : i ≤ Y.length := by cases c <;> simp_all <;> omega
  exact project_tags ((overlaps_right_short (by simpa [tag] using hshort)).mp h)

private theorem seam_self {α : Type*} {X Y : List α} {i : ℕ} (hx : 0 < X.length)
    (hy : 0 < Y.length) (h : OverlapsBy (seam X Y) (seam X Y) i) : i = X.length + Y.length := by
  have e := congrArg (List.countP Prod.fst) h.2.2.2
  simp only [seam, List.drop_append, List.take_append, List.countP_append, drop_count, take_count,
    Bool.false_eq_true, ite_false, ite_true, zero_add, List.length_append] at e
  have hi := h.le_left; have hp := h.pos
  simp only [seam, tag, List.length_append, List.length_map] at hi e
  omega


-- The equality case: both old labels are nonempty. Recode by side of the cut and
-- join the target's old prefix to the source's old suffix, with no separator letter.
private theorem join_sides {S P α : Type u} {Q : S → P → Prop} {w : S → P → ℕ}
    {ls : S → List α} {lp : P → List α} (h : Realizes Q w ls lp) (u : S) (v : P)
    (a : S → Bool) (b : P → Bool) (ha : a u = true) (hb : b v = false)
    (shift : ∀ s p, Q s p → a s = b p) (fresh : ¬ Q u v)
    (hx : 0 < (ls u).length) (hy : 0 < (lp v).length)
    (total : (ls u).length + (lp v).length = w u v) :
    ∃ (β : Type u) (ls' : S → List β) (lp' : P → List β),
      Realizes (fun s p => Q s p ∨ s = u ∧ p = v) w ls' lp' := by
  classical
  let T := seam (ls u) (lp v)
  have len : T.length = w u v := by simp [T, seam, tag, ← total, Nat.add_comm]
  let A s := if s = u then T else tag (a s) (ls s)
  let B p := if p = v then T else tag (b p) (lp p)
  have old {s p} (e : Q s p) : OverlapsBy (tag (a s) (ls s)) (tag (b p) (lp p)) (w s p) := by
    rw [shift s p e]; exact (overlapsBy_map_iff (Prod.mk_right_injective _)).mpr (h.edge s p e)
  refine ⟨_, A, B, ?_⟩
  constructor
  · intro s p e; rcases e with e | ⟨rfl, rfl⟩
    · by_cases hs : s = u
      · subst s
        have hp : p ≠ v := fun ep => fresh (ep ▸ e)
        simp only [A, B, ite_eq_left, ite_eq_right hp]
        apply (overlaps_left_short (by simpa [tag] using (h.edge u p e).le_left)).mpr
        simpa only [ha] using old e
      · by_cases hp : p = v
        · subst p; simp only [A, B, ite_eq_right hs, ite_eq_left]
          apply (overlaps_right_short (by simpa [tag] using (h.edge s v e).le_right)).mpr
          simpa only [hb] using old e
        · simpa only [A, B, ite_eq_right hs, ite_eq_right hp] using old e
    · simp only [A, B, ite_eq_left]; rw [← len]
      exact ⟨by omega, le_rfl, le_rfl, by simp⟩
  · intro s p i ho
    by_cases hs : s = u
    · subst s; by_cases hp : p = v
      · subst p; simp only [A, B, ite_eq_left] at ho
        exact ⟨.inr ⟨rfl, rfl⟩, (seam_self hx hy ho).trans total |>.ge⟩
      · simp only [A, B, ite_eq_left, ite_eq_right hp] at ho
        obtain ⟨he, hi⟩ := h.sound u p i (seam_left hx ho)
        exact ⟨.inl he, hi⟩
    · by_cases hp : p = v
      · subst p; simp only [A, B, ite_eq_right hs, ite_eq_left] at ho
        obtain ⟨he, hi⟩ := h.sound s v i (seam_right hy ho)
        exact ⟨.inl he, hi⟩
      · simp only [A, B, ite_eq_right hs, ite_eq_right hp] at ho
        obtain ⟨he, hi⟩ := h.sound s p i (project_tags ho)
        exact ⟨.inl he, hi⟩
  · intro s; by_cases hs : s = u
    · subst s; exact .inr ⟨v, .inr ⟨rfl, rfl⟩, by simp [A, len]⟩
    · simp only [A, ite_eq_right hs, tag, List.length_map]
      exact (h.left_max s).imp_right fun ⟨p, e, m⟩ => ⟨p, .inl e, m⟩
  · intro p; by_cases hp : p = v
    · subst p; exact .inr ⟨u, .inr ⟨rfl, rfl⟩, by simp [B, len]⟩
    · simp only [B, ite_eq_right hp, tag, List.length_map]
      exact (h.right_max p).imp_right fun ⟨s, e, m⟩ => ⟨s, .inl e, m⟩

private theorem separates_c4 {S P : Type*} {R : S → P → Prop} (h : Separates R) : IsC4Free R := by
  intro u s p v hs hp h₁ h₂ h₃ h₄
  obtain ⟨a, b, au, bv, split⟩ := h u v h₂
  have m := split u p h₁ (by simp [hp]); have n := split s p h₃ (by simp [hp])
  have l := split s v h₄ (by simp [hs.symm])
  rw [au] at m; rw [bv] at l; simp_all

private theorem extend_forest {S P α : Type u} {Q : S → P → Prop} {w : S → P → ℕ}
    {ls : S → List α} {lp : P → List α} (h : Realizes Q w ls lp) (u : S) (v : P)
    (hnot : ¬ Q u v) (hn : 0 < w u v) (hmax : ∀ s p, Q s p → w s p ≤ w u v)
    (hsplit : Separates (fun s p => Q s p ∨ s = u ∧ p = v))
    (hr : SatisfiesP4Rule (fun s p => Q s p ∨ s = u ∧ p = v) w) :
    ∃ (β : Type u) (ls' : S → List β) (lp' : P → List β),
      Realizes (fun s p => Q s p ∨ s = u ∧ p = v) w ls' lp' := by
  have ha : (ls u).length ≤ w u v := (h.left_max u).elim (fun e => by omega)
    (fun ⟨p, he, m⟩ => m ▸ hmax u p he)
  have hb : (lp v).length ≤ w u v := (h.right_max v).elim (fun e => by omega)
    (fun ⟨s, he, m⟩ => m ▸ hmax s v he)
  by_cases gap : (ls u).length + (lp v).length < w u v
  · exact fresh_add h u v hnot hn gap
  by_cases zx : (ls u).length = 0
  · exact zero_left_add h u v hn zx (by omega) hmax hr
  by_cases zy : (lp v).length = 0
  · have ht : SatisfiesP4Rule (fun p s => Q s p ∨ p = v ∧ s = u) (fun p s => w s p) := by
      intro p p' s s' h₁ h₂ h₃ h₄ hm
      simp only [and_comm] at h₁ h₂ h₃ h₄
      simpa only [Nat.add_comm] using hr s' s p' p h₃ h₂ h₁ h₄ (by simpa only [max_comm] using hm)
    obtain ⟨β, a, b, r⟩ := zero_left_add (transpose_realizes h) v u hn
      (by simpa using zy) (by simp only [List.length_reverse]; omega) (fun p s e => hmax s p e) ht
    exact ⟨β, (fun s => (b s).reverse), (fun p => (a p).reverse),
      by simpa only [and_comm] using transpose_realizes r⟩
  obtain ⟨p, hep, hwp⟩ := (h.left_max u).resolve_left zx
  obtain ⟨s, hes, hws⟩ := (h.right_max v).resolve_left zy
  obtain ⟨a, b, au, bv, split⟩ := hsplit u v (.inr ⟨rfl, rfl⟩)
  have side : ∀ s p, Q s p → a s = b p := fun s p e => split s p (.inl e)
    (by rintro ⟨rfl, rfl⟩; exact hnot e)
  have missing : ¬ (Q s p ∨ s = u ∧ p = v) := by
    rintro (he | ⟨rfl, rfl⟩)
    · have := side s p he; have := side s v hes; have := side u p hep; simp_all
    · exact hnot hep
  have sum := hr u s p v (.inl hep) (.inr ⟨rfl, rfl⟩) (.inl hes) missing
    (max_le (hmax u p hep) (hmax s v hes))
  exact join_sides h u v a b au bv side hnot (by omega) (by omega) (by omega)

private theorem forest_labels {S P : Type u} (E : Finset (S × P))
    (w : S → P → ℕ) (hpos : ∀ e ∈ E, 0 < w e.1 e.2)
    (hc : Separates (fun s p => (s, p) ∈ E))
    (hrule : SatisfiesP4Rule (fun s p => (s, p) ∈ E) w) :
    ∃ (α : Type u) (ls : S → List α) (lp : P → List α),
      Realizes (fun s p => (s, p) ∈ E) w ls lp := by
  apply realize_by_inserting E w (fun R => Separates R ∧ SatisfiesP4Rule R w) _ _ hpos ⟨hc, hrule⟩
  · intro R Q good sub
    constructor
    · intro u v he
      obtain ⟨a, b, au, bv, split⟩ := good.1 u v (sub u v he)
      exact ⟨a, b, au, bv, fun s p e => split s p (sub s p e)⟩
    · intro s s' p p' h₁ h₂ h₃ h₄ hm
      have hs : s ≠ s' := by rintro rfl; exact h₄ h₁
      have hp : p ≠ p' := by rintro rfl; exact h₄ h₃
      apply good.2 s s' p p' (sub _ _ h₁) (sub _ _ h₂) (sub _ _ h₃) _ hm
      exact fun e => separates_c4 good.1 s s' p p' hs hp (sub _ _ h₁) (sub _ _ h₂) e (sub _ _ h₃)
  · intro Q α ls lp h u v hn hp hm good
    exact extend_forest h u v hn hp hm good.1 good.2

/-- **Readability of trees: the upper bound.**
Let `S` and `P` be finite and let `R : S → P → Prop` be such that `bipGraph R` is a tree.
Then `bipReadability R ≤ p4Number R`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 3.1 and Lemma 3.3. -/
public theorem bipReadability_le_p4Number_of_isTree {S P : Type u} [Finite S]
    [Finite P] (R : S → P → Prop) (hT : (bipGraph R).IsTree) :
    bipReadability R ≤ p4Number R := by
  classical
  obtain ⟨α, l, r, h⟩ := bipReadability_spec R
  have nonempty : Set.Nonempty {k | ∃ w, IsDecomposition R w k ∧ SatisfiesP4Rule R w} :=
    ⟨_, _, (isHUBDecomposition_ovDecomposition h).1, satisfiesP4Rule_ovDecomposition h⟩
  obtain ⟨w, hd, hr⟩ := Nat.sInf_mem nonempty
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite P
  let E := Finset.univ.filter (fun e : S × P => R e.1 e.2)
  have mem : ∀ s p, (s, p) ∈ E ↔ R s p := by intro s p; simp [E]
  obtain ⟨β, a, b, hreal⟩ := forest_labels E w (fun e he => (hd _ _ ((mem _ _).mp he)).1)
    (by simpa only [mem] using separates_tree hT) (by simpa only [mem] using hr)
  obtain ⟨γ, ls, lp, real⟩ := labeling_of_realizes hd (by simpa only [mem] using hreal)
  exact bipReadability_le real

end MathlibExt.Combinatorics.Digraph.OverlapReadability
