/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import MathlibExt.GraphTheory.SnortOppositionsExistsLargeTreeSnortSecondPlayerWins
import all MathlibExt.GraphTheory.SnortOppositionsExistsLargeTreeSnortSecondPlayerWins

/-!
# Fireworks preserve second-player wins in Snort

The `n`-firework `firework G u v n` adds `n` leaves to the vertex `u` of `G` and `n` leaves to
the vertex `v`. This module defines Snort response pairs and proves that the second player wins
Snort on the `n`-firework when `|V(G)| ≤ n`, the distance from `u` to `v` is at least `3`, and
`(u, v)` and `(v, u)` are both response pairs: the position in which one player has coloured `u`
and the other `v` is lost by whoever moves next.

The second player answers the first move with `u` or `v`; one of them is legal, as no vertex is
adjacent or equal to both. Once the first player has coloured the other one of `u` and `v`, at
once or on the next move, the position on `G` is that of a response pair, possibly with one more
vertex of the first player, and the second player plays as in `G` there and answers a leaf by a
leaf of the other hub. Otherwise the second player colours the other hub, or one of its leaves,
and wins by counting: the free leaves of the second player's hub are moves that only the second
player can make, and there are at least as many of them as other moves of the first player,
where the leaves that both players may still colour count only by their parity.

## Main results

* `IsSnortResponsePair G u v`: `u ≠ v`, `u` and `v` are not adjacent, and the first player,
  having coloured `u` while the second player coloured `v`, loses when moving next.
* `snortSecondPlayerWins_firework`: the second player wins Snort on the `n`-firework of `G` at
  `(u, v)` when `(u, v)` and `(v, u)` are both response pairs, the distance from `u` to `v` is at
  least `3` and `|V(G)| ≤ n`.

## References

* Rylo Ashmore, Beth Ann Austin, Alfie M. Davies, Danny Dyer, and William Kellough, *On Graph
  Automorphisms Related to SNORT*, INTEGERS 26 (2026), Article G2 (arXiv:2506.20669),
  Definition 3 and Theorem 4 (Definition 3.1 and Theorem 3.5 in arXiv v1).
-/

namespace MetaMathlibExt

@[expose] public section

variable {V : Type*}

/-- **Snort response pairs.** In Snort on a finite graph $G$, a pair $(u, v)$ of vertices is a
response pair if $u \neq v$, $u$ and $v$ are not adjacent (so the first player colouring $u$ and
the second answering $v$ is legal), and the first player, now to move, loses from the position
in which the first player has coloured $u$ and the second player has coloured $v$.

The outcome is computed with a bound of $|V(G)| - 2$ further moves, the number of uncoloured
vertices, so the bound never cuts the game short.

Source: Ashmore, Austin, Davies, Dyer, Kellough, *On Graph Automorphisms
Related to SNORT*, INTEGERS 26 (2026), Article G2, Section 3 (response
pair). -/
def IsSnortResponsePair [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : Prop :=
  u ≠ v ∧ ¬ G.Adj u v ∧ snortMoverWins G (Fintype.card V - 2) {u} {v} = false

instance [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (n : ℕ) :
    DecidableRel (firework G u v n).Adj := by
  intro x y
  rcases x with a | ⟨i, _ | _⟩ <;> rcases y with c | ⟨j, _ | _⟩ <;>
    exact inferInstanceAs (Decidable (_ ≠ _ ∧ _))

section Reserve

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private instance legalDecidable (A B : Finset V) : DecidablePred (Legal G A B) := fun w =>
  inferInstanceAs (Decidable (w ∉ A ∧ w ∉ B ∧ ∀ x ∈ B, ¬ G.Adj w x))

-- A vertex none of whose neighbours either player may colour.
private def Quiet (A B : Finset V) (w : V) : Prop :=
  ∀ x, Legal G A B x ∨ Legal G B A x → ¬ G.Adj w x

private instance quietDecidable (A B : Finset V) : DecidablePred (Quiet G A B) := fun w =>
  inferInstanceAs (Decidable (∀ x, Legal G A B x ∨ Legal G B A x → ¬ G.Adj w x))

-- The quiet vertices both players may colour.
private def sharedSet (A B : Finset V) : Finset V :=
  Finset.univ.filter fun w => Legal G A B w ∧ Legal G B A w ∧ Quiet G A B w

-- The quiet vertices only the player who does not move may colour.
private def reserveSet (A B : Finset V) : Finset V :=
  Finset.univ.filter fun w => Legal G B A w ∧ ¬ Legal G A B w ∧ Quiet G A B w

-- The other moves of the player to move.
private def contestedSet (A B : Finset V) : Finset V :=
  Finset.univ.filter (fun w => Legal G A B w) \ sharedSet G A B

private theorem canonical_geometry (A B : Finset V) :
    ReserveGeometry G A B (contestedSet G A B) (reserveSet G A B) (sharedSet G A B) where
  disjointCU := Finset.sdiff_disjoint
  disjointCR := by
    rw [Finset.disjoint_left]
    intro w hc hr
    simp only [contestedSet, reserveSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and] at hc hr
    exact hr.2.1 hc.1
  disjointRU := by
    rw [Finset.disjoint_left]
    intro w hr hs
    simp only [reserveSet, sharedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr hs
    exact hr.2.1 hs.1
  legalR := fun r hr => by
    simp only [reserveSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact hr.1
  legalU := fun w hw => by
    simp only [sharedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact ⟨hw.1, hw.2.1⟩
  forbiddenR := fun r hr => by
    simp only [reserveSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact hr.2.1
  coverage := fun w hw => by
    by_cases hs : w ∈ sharedSet G A B
    · exact Finset.mem_union_right _ hs
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, hs⟩)
      simpa using hw
  isolated := fun w hw x hx => by
    rcases Finset.mem_union.mp hw with hr | hs
    · simp only [reserveSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact hr.2.2 x hx
    · simp only [sharedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact hs.2.2 x hx

-- The player to move loses once the opponent's quiet reserve covers every other move, plus
-- one for the parity of the shared quiet vertices.
private theorem loses_of_count (k : ℕ) (A B : Finset V)
    (hk : Fintype.card V ≤ k + (A ∪ B).card)
    (h : (contestedSet G A B).card + (sharedSet G A B).card % 2 ≤ (reserveSet G A B).card) :
    snortMoverWins G k A B = false := by
  rw [← fuel_ge G k (2 * k) A B hk (by omega)]
  exact reservoir_loses G k A B _ _ _ (canonical_geometry G A B) h

end Reserve

section Firework

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (n : ℕ)

-- The hub of the leaves tagged `b`: `u` for `false` and `v` for `true`.
private def fwHub (b : Bool) : V := bif b then v else u

omit [Fintype V] [DecidableEq V] in
@[simp] private theorem fwHub_false : fwHub u v false = u := rfl

omit [Fintype V] [DecidableEq V] in
@[simp] private theorem fwHub_true : fwHub u v true = v := rfl

omit [Fintype V] [DecidableEq V] in
private theorem fwHub_ne {u v : V} (huv : u ≠ v) (b : Bool) : fwHub u v b ≠ fwHub u v (!b) := by
  cases b
  · exact huv
  · exact huv.symm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem fw_adj_inl (a c : V) :
    (firework G u v n).Adj (Sum.inl a) (Sum.inl c) ↔ G.Adj a c := by
  simp only [firework, SimpleGraph.fromRel_adj, ne_eq, Sum.inl.injEq]
  rw [G.adj_comm c a, or_self]
  exact ⟨And.right, fun h => ⟨h.ne, h⟩⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem fw_adj_leaf (i : Fin n) (b : Bool) (x : V ⊕ (Fin n × Bool)) :
    (firework G u v n).Adj (Sum.inr (i, b)) x ↔ x = Sum.inl (fwHub u v b) := by
  cases x <;> cases b <;> simp [firework, fwHub, eq_comm]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem fw_adj_leaf' (i : Fin n) (b : Bool) (x : V ⊕ (Fin n × Bool)) :
    (firework G u v n).Adj x (Sum.inr (i, b)) ↔ x = Sum.inl (fwHub u v b) := by
  rw [SimpleGraph.adj_comm, fw_adj_leaf]

-- The coloured vertices of one player: `A` in `G` and the leaves `S` of the hub `fwHub u v b`.
private def fwPos (b : Bool) (A : Finset V) (S : Finset (Fin n)) : Finset (V ⊕ (Fin n × Bool)) :=
  A.image Sum.inl ∪ S.image (fun i => Sum.inr (i, b))

omit [Fintype V] [DecidableRel G.Adj] in
variable {n} in
private theorem fw_legal_base (b : Bool) (A B : Finset V) (S T : Finset (Fin n))
    (hv : fwHub u v (!b) ∈ B) (w : V) :
    Sum.inl w ∉ fwPos n b A S ∧ Sum.inl w ∉ fwPos n (!b) B T ∧
      (∀ x ∈ fwPos n (!b) B T, ¬ (firework G u v n).Adj (Sum.inl w) x) ↔
    w ∉ A ∧ w ∉ B ∧ (∀ x ∈ B, ¬ G.Adj w x) := by
  constructor
  · rintro ⟨ha, hb, hadj⟩
    refine ⟨fun h => ha ?_, fun h => hb ?_, fun x hx h => hadj (Sum.inl x) ?_
      ((fw_adj_inl G u v n w x).mpr h)⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
  · rintro ⟨ha, hb, hadj⟩
    refine ⟨by simp [fwPos, ha], by simp [fwPos, hb], ?_⟩
    intro x hx
    simp only [fwPos, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with ⟨c, hc, rfl⟩ | ⟨i, _, rfl⟩
    · rw [fw_adj_inl]
      exact hadj c hc
    · rw [fw_adj_leaf']
      intro h
      exact hb (Sum.inl.inj h ▸ hv)

omit [Fintype V] [DecidableRel G.Adj] in
variable {n} in
private theorem fw_legal_leaf (b : Bool) (A B : Finset V) (S T : Finset (Fin n))
    (hu : fwHub u v b ∈ A) (hv : fwHub u v (!b) ∈ B) (hd : Disjoint A B) (i : Fin n)
    (c : Bool) :
    Sum.inr (i, c) ∉ fwPos n b A S ∧ Sum.inr (i, c) ∉ fwPos n (!b) B T ∧
      (∀ x ∈ fwPos n (!b) B T, ¬ (firework G u v n).Adj (Sum.inr (i, c)) x) ↔
    c = b ∧ i ∉ S := by
  have hnot : fwHub u v b ∉ B := fun h => Finset.disjoint_left.mp hd hu h
  have hc : c = b ∨ c = !b := by cases b <;> cases c <;> simp
  rcases hc with rfl | rfl
  · simp only [fwPos, Finset.mem_union, Finset.mem_image, true_and]
    constructor
    · rintro ⟨h, _, _⟩
      exact fun hi => h (Or.inr ⟨i, hi, rfl⟩)
    · intro hi
      refine ⟨?_, ?_, ?_⟩
      · rintro (⟨a, _, h⟩ | ⟨j, hj, h⟩)
        · exact Sum.inr_ne_inl h.symm
        · exact hi ((Prod.mk.inj (Sum.inr.inj h)).1 ▸ hj)
      · rintro (⟨a, _, h⟩ | ⟨j, _, h⟩)
        · exact Sum.inr_ne_inl h.symm
        · exact Bool.not_ne_self c (Prod.mk.inj (Sum.inr.inj h)).2
      · rintro x (⟨a, ha, rfl⟩ | ⟨j, _, rfl⟩) h
        · rw [fw_adj_leaf, Sum.inl.injEq] at h
          exact hnot (h ▸ ha)
        · rw [fw_adj_leaf] at h
          exact Sum.inr_ne_inl h
  · simp only [Bool.not_eq_self, false_and, iff_false, not_and, not_forall, not_not]
    intro _ _
    refine ⟨Sum.inl (fwHub u v (!b)), ?_, (fw_adj_leaf G u v n i (!b) _).mpr rfl⟩
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)

omit [Fintype V] in
variable {n} in
private theorem fw_insert_base (b : Bool) (A : Finset V) (S : Finset (Fin n)) (w : V) :
    insert (Sum.inl w) (fwPos n b A S) = fwPos n b (insert w A) S := by
  simp [fwPos, Finset.insert_union]

omit [Fintype V] in
variable {n} in
private theorem fw_insert_leaf (b : Bool) (A : Finset V) (S : Finset (Fin n)) (i : Fin n) :
    insert (Sum.inr (i, b)) (fwPos n b A S) = fwPos n b A (insert i S) := by
  simp [fwPos, Finset.union_insert]

-- The paired strategy: answer a move of `G` as in `G`, and a leaf by a leaf of the other hub.
private theorem fw_paired [DecidableRel (firework G u v n).Adj] (b : Bool) (k : ℕ)
    (A B : Finset V) (S T : Finset (Fin n))
    (hu : fwHub u v b ∈ A) (hv : fwHub u v (!b) ∈ B) (hd : Disjoint A B)
    (heq : S.card = T.card)
    (hsize : Fintype.card V + 2 * n ≤ k + (A ∪ B).card + S.card + T.card)
    (hbase : snortMoverWins G k A B = false) :
    snortMoverWins (firework G u v n) k (fwPos n b A S) (fwPos n (!b) B T) = false := by
  induction k using Nat.strong_induction_on generalizing b A B S T with
  | ind k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      apply (losing_iff (firework G u v n) k _ _).mpr
      intro x hxa hxb hxadj
      cases x with
      | inl w =>
        obtain ⟨ha, hb, hadj⟩ := (fw_legal_base G u v b A B S T hv w).mp ⟨hxa, hxb, hxadj⟩
        have hnext := (losing_iff G k A B).mp hbase w ha hb hadj
        cases k with
        | zero => simp [snortMoverWins] at hnext
        | succ k =>
          obtain ⟨y, hyb, hya, hyadj, hlose⟩ := (winning_iff G k B (insert w A)).mp hnext
          rw [fw_insert_base]
          apply (winning_iff (firework G u v n) k _ _).mpr
          have hubA : fwHub u v (!(!b)) ∈ insert w A := by
            simpa using Finset.mem_insert_of_mem hu
          have hy := (fw_legal_base G u v (!b) B (insert w A) T S hubA y).mpr ⟨hyb, hya, hyadj⟩
          simp only [Bool.not_not] at hy
          refine ⟨Sum.inl y, hy.1, hy.2.1, hy.2.2, ?_⟩
          rw [fw_insert_base]
          apply ih k (by omega) b (insert w A) (insert y B) S T
          · exact Finset.mem_insert_of_mem hu
          · exact Finset.mem_insert_of_mem hv
          · simp only [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
            exact ⟨hya, hb, hd⟩
          · exact heq
          · have hc := colored_card_insert A B w ha hb
            have hc' := colored_card_insert B (insert w A) y hyb hya
            omega
          · exact hlose
      | inr p =>
        obtain ⟨i, c⟩ := p
        obtain ⟨hcb, hi⟩ := (fw_legal_leaf G u v b A B S T hu hv hd i c).mp ⟨hxa, hxb, hxadj⟩
        subst c
        have hs : S.card < n := by
          have hsub : S ⊂ Finset.univ := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
            intro h
            exact hi (h ▸ Finset.mem_univ i)
          simpa using Finset.card_lt_card hsub
        have ht : T.card < n := by omega
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show T.card < (Finset.univ : Finset (Fin n)).card by simpa using ht)
        have hc : (A ∪ B).card ≤ Fintype.card V := Finset.card_le_univ _
        cases k with
        | zero => omega
        | succ k =>
          rw [fw_insert_leaf]
          apply (winning_iff (firework G u v n) k _ _).mpr
          have hubA : fwHub u v (!(!b)) ∈ A := by simpa using hu
          have hy := (fw_legal_leaf G u v (!b) B A T (insert i S) hv hubA hd.symm j (!b)).mpr
            ⟨rfl, hj⟩
          simp only [Bool.not_not] at hy
          refine ⟨Sum.inr (j, !b), hy.1, hy.2.1, hy.2.2, ?_⟩
          rw [fw_insert_leaf]
          apply ih k (by omega) b A B (insert i S) (insert j T) hu hv hd
          · simp [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hj, heq]
          · rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hj]
            omega
          · have hbound : Fintype.card V ≤ k + (A ∪ B).card := by omega
            rw [fuel_stable G k A B hbound, fuel_stable G (k + 1) A B (by omega)]
            exact hbase

private theorem fw_paired_outcome [DecidableRel (firework G u v n).Adj] (b : Bool) (k : ℕ)
    (A B : Finset V) (S T : Finset (Fin n))
    (hu : fwHub u v b ∈ A) (hv : fwHub u v (!b) ∈ B) (hd : Disjoint A B)
    (heq : S.card = T.card)
    (hsize : Fintype.card V + 2 * n ≤ k + (A ∪ B).card + S.card + T.card) :
    snortMoverWins (firework G u v n) k (fwPos n b A S) (fwPos n (!b) B T) =
      snortMoverWins G k A B := by
  cases hbase : snortMoverWins G k A B with
  | false => exact fw_paired G u v n b k A B S T hu hv hd heq hsize hbase
  | true =>
    cases k with
    | zero => simp [snortMoverWins] at hbase
    | succ k =>
      obtain ⟨w, ha, hb, hadj, hlose⟩ := (winning_iff G k A B).mp hbase
      have hlegal := (fw_legal_base G u v b A B S T hv w).mpr ⟨ha, hb, hadj⟩
      apply (winning_iff (firework G u v n) k _ _).mpr
      refine ⟨Sum.inl w, hlegal.1, hlegal.2.1, hlegal.2.2, ?_⟩
      rw [fw_insert_base]
      have hubA : fwHub u v (!(!b)) ∈ insert w A := by simpa using Finset.mem_insert_of_mem hu
      simpa only [Bool.not_not] using fw_paired G u v n (!b) k B (insert w A) T S hv hubA
        (by simp [Finset.disjoint_insert_right, hb, hd.symm]) heq.symm
        (by have hc := colored_card_insert A B w ha hb; omega) hlose

-- A free leaf of a hub that the opponent has coloured is in the opponent's quiet reserve.
omit [DecidableRel G.Adj] in
private theorem fw_leaf_reserve [DecidableRel (firework G u v n).Adj] (b : Bool)
    (A B : Finset (V ⊕ (Fin n × Bool)))
    (hbB : Sum.inl (fwHub u v b) ∈ B) (hbA : Sum.inl (fwHub u v b) ∉ A) (j : Fin n)
    (hjA : Sum.inr (j, b) ∉ A) (hjB : Sum.inr (j, b) ∉ B) :
    Sum.inr (j, b) ∈ reserveSet (firework G u v n) A B := by
  simp only [reserveSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨⟨hjB, hjA, fun w hw h => ?_⟩, fun h => ?_, fun w hw h => ?_⟩
  · rw [fw_adj_leaf] at h
    subst h
    exact hbA hw
  · exact h.2.2 _ hbB ((fw_adj_leaf G u v n j b _).mpr rfl)
  · rw [fw_adj_leaf] at h
    subst h
    rcases hw with hw | hw
    · exact hw.2.1 hbB
    · exact hw.1 hbB

omit [DecidableRel G.Adj] in
private theorem fw_reserve_card [DecidableRel (firework G u v n).Adj] (b : Bool)
    (A B : Finset (V ⊕ (Fin n × Bool)))
    (hbB : Sum.inl (fwHub u v b) ∈ B) (hbA : Sum.inl (fwHub u v b) ∉ A) (J : Finset (Fin n))
    (hJ : ∀ j ∈ J, Sum.inr (j, b) ∉ A ∧ Sum.inr (j, b) ∉ B) :
    J.card ≤ (reserveSet (firework G u v n) A B).card := by
  have hinj : Function.Injective (fun j : Fin n => (Sum.inr (j, b) : V ⊕ (Fin n × Bool))) :=
    fun i j h => (Prod.mk.inj (Sum.inr.inj h)).1
  rw [← Finset.card_image_of_injective J hinj]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  exact fw_leaf_reserve G u v n b A B hbB hbA j (hJ j hj).1 (hJ j hj).2

-- When every leaf the player to move may colour is shared and quiet, the other moves of the
-- player to move are vertices of `G` other than the opponent's hub.
omit [DecidableRel G.Adj] in
private theorem fw_contested_card [DecidableRel (firework G u v n).Adj] (b : Bool)
    (A B : Finset (V ⊕ (Fin n × Bool)))
    (hbB : Sum.inl (fwHub u v b) ∈ B)
    (hleaf : ∀ i c, Legal (firework G u v n) A B (Sum.inr (i, c)) →
      Sum.inr (i, c) ∈ sharedSet (firework G u v n) A B) :
    (contestedSet (firework G u v n) A B).card + 1 ≤ Fintype.card V := by
  have hsub : contestedSet (firework G u v n) A B ⊆
      (Finset.univ.erase (fwHub u v b)).image Sum.inl := by
    intro w hw
    simp only [contestedSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and] at hw
    obtain ⟨hlegal, hns⟩ := hw
    cases w with
    | inl a =>
      refine Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
      rintro rfl
      exact hlegal.2.1 hbB
    | inr p => exact absurd (hleaf p.1 p.2 hlegal) hns
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h1
  have h3 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨fwHub u v b⟩
  omega

-- When the player to move may colour no leaf, all of their moves are vertices of `G` other
-- than the opponent's hub.
omit [DecidableRel G.Adj] in
private theorem fw_legal_card [DecidableRel (firework G u v n).Adj] (b : Bool)
    (A B : Finset (V ⊕ (Fin n × Bool)))
    (hbB : Sum.inl (fwHub u v b) ∈ B)
    (hleaf : ∀ i c, ¬ Legal (firework G u v n) A B (Sum.inr (i, c))) :
    (contestedSet (firework G u v n) A B).card +
      (sharedSet (firework G u v n) A B).card % 2 + 1 ≤ Fintype.card V := by
  have hsub : contestedSet (firework G u v n) A B ∪ sharedSet (firework G u v n) A B ⊆
      (Finset.univ.erase (fwHub u v b)).image Sum.inl := by
    intro w hw
    have hlegal : Legal (firework G u v n) A B w := by
      rcases Finset.mem_union.mp hw with h | h
      · simp only [contestedSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
          true_and] at h
        exact h.1
      · simp only [sharedSet, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact h.1
    cases w with
    | inl a =>
      refine Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
      rintro rfl
      exact hlegal.2.1 hbB
    | inr p => exact absurd hlegal (hleaf p.1 p.2)
  have hdisj : Disjoint (contestedSet (firework G u v n) A B)
      (sharedSet (firework G u v n) A B) := Finset.sdiff_disjoint
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h1
  have h2 := Nat.mod_le (sharedSet (firework G u v n) A B).card 2
  have h3 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨fwHub u v b⟩
  omega

omit [DecidableEq V] in
variable {G u v} in
private theorem two_le_card {u v : V} (huv : u ≠ v) : 2 ≤ Fintype.card V :=
  Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩

variable {u v} in
-- The response pair, at any fuel that covers the uncoloured vertices.
private theorem fw_pair_fuel (huv : u ≠ v)
    (hpair : ∀ b, snortMoverWins G (Fintype.card V - 2) {fwHub u v (!b)} {fwHub u v b} = false)
    (b : Bool) (l : ℕ) (hl : Fintype.card V - 2 ≤ l) :
    snortMoverWins G l {fwHub u v (!b)} {fwHub u v b} = false := by
  have hne : fwHub u v (!b) ≠ fwHub u v b := (fwHub_ne huv b).symm
  have h2 := two_le_card huv
  rw [fuel_ge G (Fintype.card V - 2) l _ _ ?_ hl]
  · exact hpair b
  · rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hne)]
    simp only [Finset.card_singleton]
    omega

omit [Fintype V] [DecidableRel G.Adj] in
variable {u v n} in
-- Every first move leaves `u` or `v` as a legal answer.
private theorem fw_hub_reply (huv : u ≠ v) (hdist : 3 ≤ G.edist u v)
    (x : V ⊕ (Fin n × Bool)) : ∃ b, Legal (firework G u v n) ∅ {x} (Sum.inl (fwHub u v b)) := by
  have legal_iff (w : V ⊕ (Fin n × Bool)) :
      Legal (firework G u v n) ∅ {x} w ↔ w ≠ x ∧ ¬ (firework G u v n).Adj w x := by
    simp [Legal]
  cases x with
  | inl a =>
    by_cases hv : a = v ∨ G.Adj v a
    · refine ⟨false, (legal_iff _).mpr ⟨?_, ?_⟩⟩
      · intro h
        have ha : a = u := (Sum.inl.inj h).symm
        subst ha
        have h1 : G.edist a v ≤ 1 := SimpleGraph.edist_le_one_iff_adj_or_eq.mpr <| by
          rcases hv with hv | hv
          · exact Or.inr hv
          · exact Or.inl hv.symm
        have h3 : (3 : ℕ∞) ≤ 1 := hdist.trans h1
        exact absurd h3 (by decide)
      · rw [fw_adj_inl]
        intro hadj
        have h1 : G.edist u a ≤ 1 := SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj)
        have h2 : G.edist a v ≤ 1 := SimpleGraph.edist_le_one_iff_adj_or_eq.mpr <| by
          rcases hv with hv | hv
          · exact Or.inr hv
          · exact Or.inl hv.symm
        have h3 : G.edist u v ≤ 2 :=
          (SimpleGraph.edist_triangle (v := a)).trans
            ((add_le_add h1 h2).trans (le_of_eq one_add_one_eq_two))
        have h4 : (3 : ℕ∞) ≤ 2 := hdist.trans h3
        exact absurd h4 (by decide)
    · refine ⟨true, (legal_iff _).mpr ⟨?_, ?_⟩⟩
      · intro h
        exact hv (Or.inl (Sum.inl.inj h).symm)
      · rw [fw_adj_inl]
        exact fun h => hv (Or.inr h)
  | inr p =>
    obtain ⟨i, c⟩ := p
    refine ⟨!c, (legal_iff _).mpr ⟨Sum.inl_ne_inr, ?_⟩⟩
    rw [fw_adj_leaf']
    intro h
    exact fwHub_ne huv c (Sum.inl.inj h).symm

variable {u v n} in
-- After the first move `x`, the answer `fwHub u v b` and the first player's move to the other
-- hub, the second player wins.
private theorem fw_after_other_hub [DecidableRel (firework G u v n).Adj] (huv : u ≠ v)
    (hpair : ∀ b, snortMoverWins G (Fintype.card V - 2) {fwHub u v (!b)} {fwHub u v b} = false)
    (hn : Fintype.card V ≤ n) (b : Bool) (k : ℕ) (hk : Fintype.card V + 2 * n ≤ k + 3)
    (x : V ⊕ (Fin n × Bool)) (hx : Legal (firework G u v n) ∅ {x} (Sum.inl (fwHub u v b)))
    (hxu : x ≠ Sum.inl (fwHub u v (!b))) :
    snortMoverWins (firework G u v n) k {Sum.inl (fwHub u v b)}
      (insert (Sum.inl (fwHub u v (!b))) {x}) = true := by
  have hxb : x ≠ Sum.inl (fwHub u v b) := fun h => hx.2.1 (by simp [h])
  have hxadj : ¬ (firework G u v n).Adj x (Sum.inl (fwHub u v b)) :=
    fun h => hx.2.2 x (by simp) h.symm
  have h2 := two_le_card huv
  have hne := fwHub_ne huv b
  cases x with
  | inl a =>
    have ha : a ≠ fwHub u v (!b) := fun h => hxu (by rw [h])
    have ha' : a ≠ fwHub u v b := fun h => hxb (by rw [h])
    have hadj : ¬ G.Adj a (fwHub u v b) := fun h => hxadj ((fw_adj_inl G u v n _ _).mpr h)
    have hbase := fw_pair_fuel G huv hpair b (k + 1) (by omega)
    have hG := (losing_iff G k _ _).mp hbase a (by simpa using ha) (by simpa using ha')
      (by simpa using hadj)
    have hout := fw_paired_outcome G u v n b k {fwHub u v b} (insert a {fwHub u v (!b)}) ∅ ∅
      (by simp) (by simp)
      (by simp [ha'.symm, hne]) rfl
      (by
        rw [Finset.card_union_of_disjoint
          (by simp [ha'.symm, hne]),
          Finset.card_insert_of_notMem (by simpa using ha)]
        simp only [Finset.card_singleton, Finset.card_empty]
        omega)
    simpa [fwPos, Finset.pair_comm] using hout.trans hG
  | inr p =>
    obtain ⟨i, c⟩ := p
    have hc : c = !b := by
      by_contra hcb
      have hcb' : c = b := by cases b <;> cases c <;> simp_all
      subst hcb'
      exact hxadj ((fw_adj_leaf G u v n i c _).mpr rfl)
    subst hc
    have hn0 : 0 < n := by omega
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    apply (winning_iff (firework G u v n) k _ _).mpr
    let j : Fin n := ⟨0, hn0⟩
    refine ⟨Sum.inr (j, b), by simp, by simp, ?_, ?_⟩
    · intro w hw h
      rw [fw_adj_leaf] at h
      subst h
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq,
        or_false] at hw
      exact hne hw
    · have h := fw_paired G u v n (!b) k {fwHub u v (!b)} {fwHub u v b} {i} {j}
        (by simp) (by simp) (by simpa using hne.symm) rfl
        (by
          rw [Finset.card_union_of_disjoint (by simpa using hne.symm)]
          simp only [Finset.card_singleton]
          omega)
        (fw_pair_fuel G huv hpair b k (by omega))
      simpa [fwPos, Finset.pair_comm] using h

variable {u v n} in
-- After the first move `x` and the answer `fwHub u v b`, the first player, to move, loses.
private theorem fw_loses_after_reply [DecidableRel (firework G u v n).Adj] (huv : u ≠ v)
    (hpair : ∀ b, snortMoverWins G (Fintype.card V - 2) {fwHub u v (!b)} {fwHub u v b} = false)
    (hn : Fintype.card V ≤ n) (b : Bool) (k : ℕ) (hk : Fintype.card V + 2 * n ≤ k + 2)
    (x : V ⊕ (Fin n × Bool)) (hx : Legal (firework G u v n) ∅ {x} (Sum.inl (fwHub u v b))) :
    snortMoverWins (firework G u v n) k {x} {Sum.inl (fwHub u v b)} = false := by
  have h2 := two_le_card huv
  have hne := fwHub_ne huv b
  have hxb : x ≠ Sum.inl (fwHub u v b) := fun h => hx.2.1 (by simp [h])
  have hxadj : ¬ (firework G u v n).Adj (Sum.inl (fwHub u v b)) x := hx.2.2 x (by simp)
  have hxleaf (i : Fin n) : x ≠ Sum.inr (i, b) := by
    rintro rfl
    exact hxadj ((fw_adj_leaf' G u v n i b _).mpr rfl)
  by_cases hxu : x = Sum.inl (fwHub u v (!b))
  · subst hxu
    have h := fw_paired G u v n (!b) k {fwHub u v (!b)} {fwHub u v b} ∅ ∅
      (by simp) (by simp) (by simpa using hne.symm) rfl
      (by
        rw [Finset.card_union_of_disjoint (by simpa using hne.symm)]
        simp only [Finset.card_singleton, Finset.card_empty]
        omega)
      (fw_pair_fuel G huv hpair b k (by omega))
    simpa [fwPos] using h
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    apply (losing_iff (firework G u v n) (k + 1) _ _).mpr
    intro y hya hyb hyadj
    by_cases hyu : y = Sum.inl (fwHub u v (!b))
    · subst hyu
      exact fw_after_other_hub G huv hpair hn b (k + 1) (by omega) x hx hxu
    apply (winning_iff (firework G u v n) k _ _).mpr
    have hyb' : y ≠ Sum.inl (fwHub u v b) := fun h => hyb (by simp [h])
    have hyleaf (i : Fin n) : y ≠ Sum.inr (i, b) := by
      rintro rfl
      exact hyadj _ (Finset.mem_singleton_self _) ((fw_adj_leaf G u v n i b _).mpr rfl)
    have hbA : Sum.inl (fwHub u v b) ∉ (insert y {x} : Finset (V ⊕ (Fin n × Bool))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hyb' h.symm, fun h => hxb h.symm⟩
    have hleafA (j : Fin n) :
        Sum.inr (j, b) ∉ (insert y {x} : Finset (V ⊕ (Fin n × Bool))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hyleaf j h.symm, fun h => hxleaf j h.symm⟩
    have hcard3 :
        ({Sum.inl (fwHub u v b)} ∪ insert y {x} : Finset (V ⊕ (Fin n × Bool))).card = 3 := by
      rw [colored_card_insert {x} {Sum.inl (fwHub u v b)} y hya hyb,
        Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hxb)]
      simp
    suffices hgood : ∃ z, Legal (firework G u v n) {Sum.inl (fwHub u v b)} (insert y {x}) z ∧
        (contestedSet (firework G u v n) (insert y {x})
            (insert z {Sum.inl (fwHub u v b)})).card +
          (sharedSet (firework G u v n) (insert y {x})
            (insert z {Sum.inl (fwHub u v b)})).card % 2 ≤
        (reserveSet (firework G u v n) (insert y {x}) (insert z {Sum.inl (fwHub u v b)})).card by
      obtain ⟨z, hz, hcount⟩ := hgood
      refine ⟨z, hz.1, hz.2.1, hz.2.2, ?_⟩
      apply loses_of_count _ _ _ _ _ hcount
      rw [colored_card_insert {Sum.inl (fwHub u v b)} (insert y {x}) z hz.1 hz.2.1, hcard3]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      omega
    by_cases hlegal : Legal (firework G u v n) {Sum.inl (fwHub u v b)} (insert y {x})
        (Sum.inl (fwHub u v (!b)))
    · -- The second player colours the other hub too.
      refine ⟨_, hlegal, ?_⟩
      have hres := fw_reserve_card G u v n b (insert y {x})
        (insert (Sum.inl (fwHub u v (!b))) {Sum.inl (fwHub u v b)}) (by simp) hbA Finset.univ
        (fun j _ => ⟨hleafA j, by simp⟩)
      have hcon := fw_legal_card G u v n b (insert y {x})
        (insert (Sum.inl (fwHub u v (!b))) {Sum.inl (fwHub u v b)}) (by simp) (by
          intro i c h
          refine h.2.2 (Sum.inl (fwHub u v c)) ?_ ((fw_adj_leaf G u v n i c _).mpr rfl)
          cases b <;> cases c <;> simp)
      simp only [Finset.card_univ, Fintype.card_fin] at hres
      omega
    by_cases hfree : ∃ i : Fin n, Sum.inr (i, !b) ∉ (insert y {x} : Finset (V ⊕ (Fin n × Bool)))
    · -- The second player colours a free leaf of the other hub, which nobody can colour then.
      obtain ⟨i, hi⟩ := hfree
      have hz : Legal (firework G u v n) {Sum.inl (fwHub u v b)} (insert y {x})
          (Sum.inr (i, !b)) := by
        refine ⟨by simp, hi, ?_⟩
        intro w hw h
        rw [fw_adj_leaf] at h
        subst h
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with h | h
        · exact hyu h.symm
        · exact hxu h.symm
      refine ⟨_, hz, ?_⟩
      have hres := fw_reserve_card G u v n b (insert y {x})
        (insert (Sum.inr (i, !b)) {Sum.inl (fwHub u v b)}) (by simp) hbA Finset.univ
        (fun j _ => ⟨hleafA j, by simp⟩)
      have hcon := fw_contested_card G u v n b (insert y {x})
        (insert (Sum.inr (i, !b)) {Sum.inl (fwHub u v b)}) (by simp) (by
          intro i' c h
          have hc : c = !b := by
            by_contra hcb
            have hcb' : c = b := by cases b <;> cases c <;> simp_all
            subst hcb'
            exact h.2.2 _ (by simp) ((fw_adj_leaf G u v n i' c _).mpr rfl)
          subst hc
          simp only [sharedSet, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨h, ⟨h.2.1, h.1, ?_⟩, ?_⟩
          · intro w hw hadj
            rw [fw_adj_leaf] at hadj
            subst hadj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with hw | hw
            · exact hyu hw.symm
            · exact hxu hw.symm
          · intro w hw hadj
            rw [fw_adj_leaf] at hadj
            subst hadj
            rcases hw with hw | hw
            · exact hw.2.2 _ (by simp) ((fw_adj_leaf' G u v n i (!b) _).mpr rfl)
            · exact hlegal (legal_anti (firework G u v n) {Sum.inl (fwHub u v b)} (insert y {x})
                (insert (Sum.inr (i, !b)) {Sum.inl (fwHub u v b)}) (insert y {x}) (by simp)
                (Finset.Subset.refl _) _ hw))
      simp only [Finset.card_univ, Fintype.card_fin] at hres
      omega
    · -- Every leaf of the other hub is coloured: the second player colours a leaf of its hub.
      simp only [not_exists, not_not] at hfree
      have hn0 : 0 < n := by omega
      let j : Fin n := ⟨0, hn0⟩
      have hz : Legal (firework G u v n) {Sum.inl (fwHub u v b)} (insert y {x})
          (Sum.inr (j, b)) := by
        refine ⟨by simp, hleafA j, ?_⟩
        intro w hw h
        rw [fw_adj_leaf] at h
        subst h
        exact hbA hw
      refine ⟨_, hz, ?_⟩
      have hres := fw_reserve_card G u v n b (insert y {x})
        (insert (Sum.inr (j, b)) {Sum.inl (fwHub u v b)}) (by simp) hbA (Finset.univ.erase j)
        (fun j' hj' => ⟨hleafA j', by simp [(Finset.mem_erase.mp hj').1]⟩)
      have hcon := fw_legal_card G u v n b (insert y {x})
        (insert (Sum.inr (j, b)) {Sum.inl (fwHub u v b)}) (by simp) (by
          intro i c h
          have hc : c = b ∨ c = !b := by cases b <;> cases c <;> simp
          rcases hc with hc | hc
          · rw [hc] at h
            exact h.2.2 _ (by simp) ((fw_adj_leaf G u v n i b _).mpr rfl)
          · rw [hc] at h
            exact h.1 (hfree i))
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin] at hres
      omega

end Firework

/-- **Second-player wins on fireworks in Snort.** Let $G$ be a finite simple graph and let $u$
and $v$ be vertices of $G$ whose distance in $G$ is at least $3$ (infinite distance, when $u$
and $v$ lie in different components, is allowed) such that both $(u, v)$ and $(v, u)$ are
response pairs of $G$: after the first player colours one of $u$ and $v$ and the second player
colours the other, the first player, now to move, loses. Then for every natural number $n$ at
least the number $|V(G)|$ of vertices of $G$, the second player wins Snort on the $n$-firework
of $G$ at $(u, v)$.

The source calls $(u, v)$ a response pair when the position left after these two moves is a
second-player win, that is, lost by whoever moves next; it remarks that $(v, u)$ is then a
response pair too, and its proof uses both orders. The hypothesis that the second player wins
Snort on $G$, under which the source defines response pairs, is not needed.

Source: Ashmore, Austin, Davies, Dyer, Kellough, *On Graph Automorphisms
Related to SNORT*, INTEGERS 26 (2026), Article G2, Theorem 4. -/
public theorem snortSecondPlayerWins_firework [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (huv : IsSnortResponsePair G u v)
    (hvu : IsSnortResponsePair G v u) (hdist : 3 ≤ G.edist u v) (n : ℕ)
    (hn : Fintype.card V ≤ n) [DecidableRel (firework G u v n).Adj] :
    SnortSecondPlayerWins (firework G u v n) := by
  have hne : u ≠ v := huv.1
  have hpair : ∀ b, snortMoverWins G (Fintype.card V - 2) {fwHub u v (!b)} {fwHub u v b} =
      false := by
    intro b
    cases b
    · exact hvu.2.2
    · exact huv.2.2
  have h2 := two_le_card hne
  unfold SnortSecondPlayerWins
  have hcard : Fintype.card (V ⊕ (Fin n × Bool)) = Fintype.card V + 2 * n - 2 + 1 + 1 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  rw [hcard]
  apply (losing_iff _ _ _ _).mpr
  intro x _ _ _
  obtain ⟨b, hb⟩ := fw_hub_reply G hne hdist x
  apply (winning_iff _ _ _ _).mpr
  exact ⟨Sum.inl (fwHub u v b), hb.1, hb.2.1, hb.2.2,
    fw_loses_after_reply G hne hpair hn b _ (by omega) x hb⟩

end

end MetaMathlibExt
