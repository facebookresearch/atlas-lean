/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RookGraph
public import MathlibExt.Combinatorics.SimpleGraph.SnortOppositions
public import MathlibExt.GraphTheory.SnortOppositionsExistsLargeTreeSnortSecondPlayerWins
import Mathlib.Data.Fin.Rev
import MathlibExt.GameTheory.SnortOppositionStrategy
import all MathlibExt.GraphTheory.SnortOppositionsExistsLargeTreeSnortSecondPlayerWins

/-!
# The almost-opposition strategy in Snort

After colouring the centre of an admissible set, the first player mirrors each second-player
move using an opposition on the induced subgraph outside that set.

## Rook graphs

On an `n × m` rook graph with both side lengths positive, reversing both coordinates
is an opposition if both lengths are even. Otherwise the rows or columns fixed by a
coordinate reversal lie in the closed neighborhood of a single opening cell. The
same double reversal is an opposition on the complement of those rows and columns.
In the mixed-parity case we reverse both coordinates: reversing only one, as in the
printed proof, would leave each cell in the same row or column as its image.

## References

* Rylo Ashmore, Beth Ann Austin, Alfie M. Davies, Danny Dyer, and William Kellough,
  *On Graph Automorphisms Related to SNORT*, INTEGERS 26 (2026), Article G2, pp. 1–28,
  Lemma 1 (§2, p. 4), Lemma 3 (§4, p. 14), and Theorem 11 (p. 23).
* Keiko Kakihara, *Snort: a combinatorial game*, Master's thesis, California State University,
  San Bernardino, 2010, Proposition 3.6 (p. 24), cited by Ashmore et al. for Lemma 1.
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

section RookGraphs

open SimpleGraph

private def rookGraphReversal (n m : ℕ) : rookGraph n m ≃g rookGraph n m :=
  ⟨Fin.revPerm.prodCongr Fin.revPerm, by
    intro u v
    change (rookGraph n m).Adj (u.1.rev, u.2.rev) (v.1.rev, v.2.rev) ↔ _
    simp only [rookGraph_adj, ne_eq, Prod.ext_iff, Fin.rev_inj]⟩

private theorem rookGraphReversal_involutive (n m : ℕ) :
    Function.Involutive (rookGraphReversal n m) := fun v =>
  Prod.ext (Fin.rev_rev v.1) (Fin.rev_rev v.2)

private theorem rev_eq_self_iff {n : ℕ} (i : Fin n) : i.rev = i ↔ 2 * (i : ℕ) + 1 = n := by
  rw [Fin.ext_iff, Fin.val_rev]
  have := i.isLt
  omega

private theorem compl_adj_rookGraphReversal {n m : ℕ} (v : Fin n × Fin m)
    (hn : v.1.rev ≠ v.1) (hm : v.2.rev ≠ v.2) :
    (rookGraph n m)ᶜ.Adj v (rookGraphReversal n m v) := by
  rw [compl_adj, rookGraph_adj]
  exact ⟨fun h => hn ((congrArg Prod.fst h).symm),
    fun h => h.2.elim (fun he => hn he.symm) (fun he => hm he.symm)⟩

private theorem isOpposable_rookGraph_of_even {n m : ℕ} (hn : Even n) (hm : Even m) :
    IsOpposable (rookGraph n m) := by
  refine ⟨rookGraphReversal n m, fun v => ⟨rookGraphReversal_involutive n m v, ?_⟩⟩
  have h₁ : v.1.rev ≠ v.1 := by
    rw [ne_eq, rev_eq_self_iff]
    obtain ⟨k, hk⟩ := hn
    omega
  have h₂ : v.2.rev ≠ v.2 := by
    rw [ne_eq, rev_eq_self_iff]
    obtain ⟨k, hk⟩ := hm
    omega
  have h := (compl_adj _ _ _).mp (compl_adj_rookGraphReversal v h₁ h₂)
  exact ⟨h.1.symm, h.2⟩

private theorem isAlmostOpposable_rookGraph_of_odd {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (h : Odd n ∨ Odd m) : IsAlmostOpposable (rookGraph n m) := by
  let u : Fin n × Fin m := (⟨n / 2, by omega⟩, ⟨m / 2, by omega⟩)
  let S : Set (Fin n × Fin m) := {v | v.1.rev = v.1 ∨ v.2.rev = v.2}
  have hu : u ∈ S := by
    change u.1.rev = u.1 ∨ u.2.rev = u.2
    rw [rev_eq_self_iff, rev_eq_self_iff]
    change 2 * (n / 2) + 1 = n ∨ 2 * (m / 2) + 1 = m
    rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
    · left; omega
    · right; omega
  refine ⟨u, S, hu, ?_, ?_⟩
  · intro v hv
    by_cases huv : u = v
    · exact Set.mem_insert_iff.mpr (Or.inl huv.symm)
    refine Set.mem_insert_iff.mpr (Or.inr (rookGraph_adj.mpr ⟨huv, ?_⟩))
    change v.1.rev = v.1 ∨ v.2.rev = v.2 at hv
    rw [rev_eq_self_iff, rev_eq_self_iff] at hv
    rcases hv with hv | hv
    · left
      apply Fin.ext
      change n / 2 = (v.1 : ℕ)
      omega
    · right
      apply Fin.ext
      change m / 2 = (v.2 : ℕ)
      omega
  · obtain ⟨f, hf, _⟩ := (exists_compatible_opposition_iff (S := S)
      (rookGraphReversal_involutive n m)).mpr (fun v hv => by
        change ¬ (v.1.rev = v.1 ∨ v.2.rev = v.2) at hv
        refine ⟨?_, compl_adj_rookGraphReversal v (not_or.mp hv).1 (not_or.mp hv).2⟩
        change ¬ (v.1.rev.rev = v.1.rev ∨ v.2.rev.rev = v.2.rev)
        simpa only [Fin.rev_rev, eq_comm] using hv)
    exact ⟨f, hf⟩

/-- **Snort on the rook's graph.** For natural numbers $n \ge 1$ and $m \ge 1$, the
second player wins Snort on the rook's graph of the $n \times m$ board (the Peaceable
Rooks game) if and only if $n$ and $m$ are both even.

Source: Ashmore, Austin, Davies, Dyer, Kellough, *On Graph Automorphisms
Related to SNORT*, INTEGERS 26 (2026), Article G2, Theorem 11. -/
public theorem snortSecondPlayerWins_rookGraph_iff (n m : ℕ) (hn : 1 ≤ n)
    (hm : 1 ≤ m) : SnortSecondPlayerWins (SimpleGraph.rookGraph n m) ↔ Even n ∧ Even m := by
  refine ⟨fun h => ?_, fun h => snortSecondPlayerWins_of_isOpposable _
    (isOpposable_rookGraph_of_even h.1 h.2)⟩
  by_contra hne
  rw [not_and_or, Nat.not_even_iff_odd, Nat.not_even_iff_odd] at hne
  have hfirst := snortFirstPlayerWins_of_isAlmostOpposable _
    (isAlmostOpposable_rookGraph_of_odd hn hm hne)
  rw [SnortFirstPlayerWins] at hfirst
  rw [SnortSecondPlayerWins, hfirst] at h
  contradiction

end RookGraphs

end MetaMathlibExt
