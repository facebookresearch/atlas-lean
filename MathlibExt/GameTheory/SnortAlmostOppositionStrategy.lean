/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SnortOppositions
public import MathlibExt.GraphTheory.SnortOppositionsExistsLargeTreeSnortSecondPlayerWins
import all MathlibExt.GraphTheory.SnortOppositionsExistsLargeTreeSnortSecondPlayerWins

/-!
# The almost-opposition strategy in Snort

After colouring the centre of an admissible set, the first player mirrors each second-player
move using an opposition on the induced subgraph outside that set.

## References

* Rylo Ashmore, Beth Ann Austin, Alfie M. Davies, Danny Dyer, and William Kellough,
  *On Graph Automorphisms Related to SNORT*, INTEGERS 26 (2026), Article G2, Lemma 3 (§4, p. 14).
-/

namespace MetaMathlibExt

variable {V : Type*}

/-- **First player wins Snort.** Let $G$ be a finite simple graph. In Snort on $G$ the two players
alternately colour a vertex that is not yet coloured and is not adjacent to any vertex coloured
by the opponent, and a player with no legal move loses. The first player wins Snort on $G$ when
the player who moves first has a winning strategy from the position in which no vertex is
coloured.

Source: Ashmore, Austin, Davies, Dyer, Kellough, *On Graph Automorphisms
Related to SNORT*, INTEGERS 26 (2026), Article G2, Section 1. -/
@[expose] public def SnortFirstPlayerWins [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  snortMoverWins G (Fintype.card V) ∅ ∅ = true

-- `P` records the second player's stones outside the deletion. The first player's stones
-- are the opening vertex together with their images under the opposition.
private theorem snortMoverWins_eq_false_after_opening [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V} {S : Set V}
    (hu : u ∈ S) (hS : S ⊆ insert u (G.neighborSet u))
    {f : G.induce Sᶜ ≃g G.induce Sᶜ} (hf : IsOpposition _ f)
    (k : ℕ) (P : Finset ↥Sᶜ)
    (hbudget : Fintype.card V ≤ k +
      (P.image Subtype.val ∪ insert u (P.image fun x => (f x : V))).card) :
    snortMoverWins G k (P.image Subtype.val) (insert u (P.image fun x => (f x : V))) = false := by
  induction k using Nat.strong_induction_on generalizing P with
  | ind k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      let A := P.image Subtype.val
      let B := insert u (P.image fun x => (f x : V))
      change Fintype.card V ≤ k + 1 + (A ∪ B).card at hbudget
      change snortMoverWins G (k + 1) A B = false
      apply (losing_iff G k A B).mpr
      intro v hvA hvB hvAdj
      have huB : u ∈ B := Finset.mem_insert_self _ _
      have hvS : v ∉ S := by
        intro hv
        rcases Set.mem_insert_iff.mp (hS hv) with rfl | hadj
        · exact hvB huB
        · exact hvAdj u huB (G.adj_symm hadj)
      let x : ↥Sᶜ := ⟨v, hvS⟩
      let w : V := f x
      have memB (y : ↥Sᶜ) (hy : y ∈ P) : (f y : V) ∈ B :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy)
      have hwA : w ∉ A := by
        intro hw
        obtain ⟨y, hy, hyw⟩ := Finset.mem_image.mp hw
        have he : y = f x := Subtype.ext hyw
        subst y
        exact hvB (by simpa only [(hf x).1] using memB (f x) hy)
      have hwB : w ∉ B := by
        intro hw
        rcases Finset.mem_insert.mp hw with hwu | hw
        · apply (f x).property
          change w ∈ S
          simpa only [hwu] using hu
        · obtain ⟨y, hy, hyw⟩ := Finset.mem_image.mp hw
          have he : y = x := f.injective (Subtype.ext hyw)
          subst y
          exact hvA (Finset.mem_image_of_mem _ hy)
      have hwAdj (z : V) (hz : z ∈ A) : ¬ G.Adj w z := by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        intro hadj
        have hmap : (G.induce Sᶜ).Adj (f (f x)) (f y) := f.map_adj_iff.mpr hadj
        rw [(hf x).1] at hmap
        exact hvAdj _ (memB y hy) hmap
      have hw := legal_after G A B v w ⟨hwB, hwA, hwAdj⟩
        (fun h => (hf x).2.1 (Subtype.ext h)) (fun h => (hf x).2.2 h.symm)
      have hcard : (insert v A ∪ insert w B).card = (A ∪ B).card + 2 := by
        rw [colored_card_insert B (insert v A) w hw.1 hw.2.1,
          colored_card_insert A B v hvA hvB]
      cases k with
      | zero =>
        -- Two fresh vertices would exceed the one remaining move allowed by the budget.
        have hle := Finset.card_le_univ (insert v A ∪ insert w B)
        omega
      | succ k =>
        apply (winning_iff G k B (insert v A)).mpr
        refine ⟨w, hw.1, hw.2.1, hw.2.2, ?_⟩
        have hA : (insert x P).image Subtype.val = insert v A := by
          simp only [Finset.image_insert]
          rfl
        have hB : insert u ((insert x P).image fun y => (f y : V)) = insert w B := by
          rw [Finset.image_insert, Finset.insert_comm]
        rw [← hA, ← hB]
        apply ih k (by omega) (insert x P)
        rw [hA, hB]
        omega

/-- **Almost opposable graphs are first-player wins in Snort.** For every finite simple graph $G$
that is almost opposable, the first player wins Snort on $G$.

Source: Ashmore, Austin, Davies, Dyer, Kellough, *On Graph Automorphisms
Related to SNORT*, INTEGERS 26 (2026), Article G2, Lemma 3. -/
public theorem snortFirstPlayerWins_of_isAlmostOpposable [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : IsAlmostOpposable G) :
    SnortFirstPlayerWins G := by
  obtain ⟨u, S, hu, hS, f, hf⟩ := h
  have hpos := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨u⟩)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  unfold SnortFirstPlayerWins
  rw [hk, winning_iff]
  refine ⟨u, by simp, by simp, by simp, ?_⟩
  simpa using snortMoverWins_eq_false_after_opening G hu hS hf k ∅ (by simp [hk])

end MetaMathlibExt
