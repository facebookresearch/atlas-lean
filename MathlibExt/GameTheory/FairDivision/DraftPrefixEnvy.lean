/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # Worst approved-item envy under a fixed order of turns -/

@[expose] public section
namespace MathlibExt.GameTheory.DraftPrefixEnvy

open Finset

/-- **Sincerity for binary values on a two-agent draft history.** In $n$ successive picks
let $D$ mark turns of the rival, and $H$ mark positions at which an item approved by the
first captain was taken. If the first captain's turn precedes a later approved pick, that
captain must also have selected an approved item: the later one was still available.
This test makes no assumption on how the rival chooses or how ties within either value
class are resolved. It also holds after thresholding any sincere ordinal draft at a cutoff.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Chapter 9, pp. 171–172, describes sequential
selection and team captains. This binary approval test for a fixed turn order is defined here. -/
def Sincere {n : ℕ} (D H : Finset (Fin n)) := ∀ i ∉ D, ∀ j ∈ H, i < j → i ∈ H

private def initial (n k : ℕ) := univ.filter fun i : Fin n => i.val < k

/-- **Prefix criterion for binary envy up to a given number of items.** Fix any turn order
between two captains and an integer allowance $e≥0$. In every history consistent with
sincere approved-item picks by the first captain, the rival gets at most $e$ more approved
items exactly when the rival leads by at most $e$ turns in every prefix. A maximizing
prefix is an attainable binary approval history.
Discarding that many approved rival items suffices; the result concerns binary values.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Chapter 9, pp. 171–172, describes picking from a
remaining set. The exact deterministic prefix criterion for binary envy is derived here. -/
theorem prefix_test {n : ℕ} (D : Finset (Fin n)) (e : ℕ) :
    (∀ H, Sincere D H → (H ∩ D).card ≤ (H \ D).card + e) ↔
      ∀ k ≤ n, ((univ.filter fun i : Fin n => i.val < k) ∩ D).card ≤
        ((univ.filter fun i : Fin n => i.val < k) \ D).card + e := by
  change _ ↔ ∀ k ≤ n, (initial n k ∩ D).card ≤ (initial n k \ D).card + e
  have mem (i : Fin n) (k : ℕ) : i ∈ initial n k ↔ i.val < k := by simp [initial]
  constructor
  · intro all k _; apply all; intro i _ j hj before
    exact (mem i k).2 (lt_trans before ((mem j k).1 hj))
  · intro test H law; by_cases empty : H ∩ D = ∅
    · simp [empty]
    · have ne := nonempty_iff_ne_empty.mpr empty; let j := (H ∩ D).max' ne
      have hj : j ∈ H ∩ D := max'_mem ..
      have bigger : H ∩ D ⊆ initial n (j.val + 1) ∩ D := by
        intro i h; refine mem_inter.mpr ⟨(mem ..).2 ?_, (mem_inter.mp h).2⟩
        exact Nat.lt_succ_of_le (le_max' _ i h)
      have smaller : initial n (j.val + 1) \ D ⊆ H \ D := by
        intro i h; obtain ⟨hi, nd⟩ := mem_sdiff.mp h; apply mem_sdiff.mpr; refine ⟨?_, nd⟩
        have neq : i ≠ j := fun same => nd (same ▸ (mem_inter.mp hj).2)
        have le : i.val ≤ j.val := Nat.le_of_lt_succ ((mem ..).1 hi)
        exact law i nd j (mem_inter.mp hj).1 (lt_of_le_of_ne le neq)
      exact (card_le_card bigger).trans ((test _ j.isLt).trans
        (Nat.add_le_add_right (card_le_card smaller) e))

/-- **Sharp envy allowance attained by a prefix.** For every finite two-agent turn sequence
there is a prefix whose positive rival turn lead equals the least uniform binary-envy
allowance. This bound is sharp even with a common ranking of items.
In particular, a terminal count tie does not by itself guarantee envy-freeness. Taking the
empty prefix handles schedules in which the rival never leads.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Chapter 9, pp. 171–172, provides the sequential
selection setting. The worst-prefix witness and exact least allowance are proved here. -/
theorem worst {n : ℕ} (D : Finset (Fin n)) : ∃ k ≤ n,
    let H := univ.filter fun i : Fin n => i.val < k
    Sincere D H ∧ IsLeast {e : ℕ | ∀ S, Sincere D S → (S ∩ D).card ≤ (S \ D).card + e}
      ((H ∩ D).card - (H \ D).card) := by
  let lead := fun k => (initial n k ∩ D).card - (initial n k \ D).card
  obtain ⟨k, hk, highest⟩ := exists_max_image (range (n + 1)) lead ⟨0, by simp⟩
  refine ⟨k, by simpa using hk, ?_⟩; intro H; constructor
  · intro i _ j hj before; simp only [H, mem_filter, mem_univ, true_and] at *
    exact lt_trans before hj
  · refine ⟨(prefix_test D _).2 ?_, ?_⟩
    · intro j hj; have le := highest j (mem_range.mpr (by omega)); change lead j ≤ lead k at le
      change (initial n j ∩ D).card ≤ (initial n j \ D).card + lead k; dsimp [lead] at le ⊢; omega
    · intro e he; have h := (prefix_test D e).1 he k (by simpa using hk)
      change (H ∩ D).card ≤ (H \ D).card + e at h; omega

/-- **Sharp protection against reassigned turns.** Allow up to $r$ originally own turns to
be reassigned to the rival before sincere picking. In a prefix with $A$ own and $B$ rival
turns, put $s=\min(r,A)$. A uniform approved-item envy allowance $e$ holds for every such
reassignment and every sincere binary valuation history exactly when $B+s≤A-s+e$ for
every prefix. The extremizing reassignment may depend on the prefix. Both reassignments and
envy allowances are integer counts, and ties in utility remain permissible.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Chapter 9, pp. 171–172, describes the underlying
selection game. The robust turn-reassignment criterion is proved here. -/
theorem reassign {n : ℕ} (D : Finset (Fin n)) (r e : ℕ) :
    (∀ F : Finset (Fin n), Disjoint F D → F.card ≤ r → ∀ H, Sincere (D ∪ F) H →
      (H ∩ (D ∪ F)).card ≤ (H \ (D ∪ F)).card + e) ↔ ∀ k ≤ n,
      let P := univ.filter fun i : Fin n => i.val < k
      let a := (P \ D).card; let b := (P ∩ D).card; let s := min r a
      b + s ≤ a - s + e := by
  have counts (P F : Finset (Fin n)) (dis : Disjoint F D) :
      (P ∩ (D ∪ F)).card = (P ∩ D).card + (P ∩ F).card ∧
        (P \ (D ∪ F)).card = (P \ D).card - (P ∩ F).card := by
    have no {i} (f : i ∈ F) : i ∉ D := fun d => disjoint_left.mp dis f d
    have sub : P ∩ F ⊆ P \ D := by
      intro i h; obtain ⟨a, b⟩ := mem_inter.mp h; exact mem_sdiff.mpr ⟨a, no b⟩
    have eq : P \ (D ∪ F) = (P \ D) \ (P ∩ F) := by ext i; simp; tauto
    rw [inter_union_distrib_left, card_union_of_disjoint, eq, card_sdiff_of_subset sub]
    · exact ⟨rfl, rfl⟩
    · apply disjoint_left.mpr; intro i x y; exact no (mem_inter.mp y).2 (mem_inter.mp x).2
  constructor
  · intro all k hk P a b s
    obtain ⟨F, sub, card⟩ := exists_subset_card_eq (show s ≤ (P \ D).card from min_le_right ..)
    have dis : Disjoint F D := disjoint_left.mpr fun i hf hd => (mem_sdiff.mp (sub hf)).2 hd
    have cap : F.card ≤ r := by rw [card]; exact min_le_left ..
    have test := (prefix_test (D ∪ F) e).1 (all F dis cap) k hk
    change (P ∩ (D ∪ F)).card ≤ (P \ (D ∪ F)).card + e at test
    have smaller : F ⊆ P := fun i hi => (mem_sdiff.mp (sub hi)).1
    rw [(counts P F dis).1, (counts P F dis).2, inter_eq_right.mpr smaller, card] at test
    exact test
  · intro all F dis cap; apply (prefix_test (D ∪ F) e).2; intro k hk
    let P := univ.filter fun i : Fin n => i.val < k
    change (P ∩ (D ∪ F)).card ≤ (P \ (D ∪ F)).card + e
    rw [(counts P F dis).1, (counts P F dis).2]; have test := all k hk
    change (P ∩ D).card + min r (P \ D).card ≤ (P \ D).card - min r (P \ D).card + e at test
    have one : (P ∩ F).card ≤ r := (card_le_card inter_subset_right).trans cap
    have two : (P ∩ F).card ≤ (P \ D).card := by
      apply card_le_card; intro i hi; obtain ⟨p, f⟩ := mem_inter.mp hi
      exact mem_sdiff.mpr ⟨p, fun d => disjoint_left.mp dis f d⟩
    omega

end MathlibExt.GameTheory.DraftPrefixEnvy
