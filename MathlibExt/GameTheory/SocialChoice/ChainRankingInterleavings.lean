/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Pairwise-support maximization with two fixed internal rankings -/

@[expose] public section
namespace MathlibExt.GameTheory.ChainRankingInterleavings

open Finset

/-- **Interleaving score for two fixed chains.** Candidates of each chain appear in increasing
index order. For a cross-chain pair $(i,j)$, placing the first-chain member earlier earns
$f_{ij}$ and the reverse earns $g_{ij}$. Within-chain pairs have the same score for all
merges and are omitted. A word records chain choices in reverse chronological order, with
false for the first chain and true for the second. Each choice fixes the candidate index.
The tables can be voter support counts or more general integer weights.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.2, p. 218, defines social rankings. The
constrained pairwise-agreement scoring relation is defined here. -/
inductive Merge (f g : ℕ → ℕ → ℤ) : ℕ → ℕ → List Bool → ℤ → Prop where
  | nil : Merge f g 0 0 [] 0
  | left {m n w z} : Merge f g m n w z →
      Merge f g (m + 1) n (false::w) (z+∑ j ∈ range n, g m j)
  | right {m n w z} : Merge f g m n w z →
      Merge f g m (n + 1) (true::w) (z+∑ i ∈ range m, f i n)

/-- **Optimal score and maximizing words.** For prefixes of lengths $m,n$, the returned
pair consists of a score and a finite set of interleavings. Appending a candidate from one
chain contributes the cross-chain support for the opposite prefix being earlier. Keep both
last-choice branches on equal scores, and otherwise keep only the better one. The zero-zero
entry has one (empty) word. No tie-breaking of rankings is imposed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.5, p. 220, compares candidates pairwise.
This two-chain table is defined here. -/
def table (f g : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ × Finset (List Bool)
  | 0, 0 => (0,{[]})
  | m + 1, 0 => let A := table f g m 0; (A.1, A.2.image (List.cons false))
  | 0, n + 1 => let B := table f g 0 n; (B.1, B.2.image (List.cons true))
  | m + 1, n + 1 =>
    let A := table f g m (n + 1); let B := table f g (m + 1) n
    let a := A.1+∑ j ∈ range (n + 1), g m j; let b := B.1+∑ i ∈ range (m + 1), f i n
    (max a b, (if b ≤ a then A.2.image (List.cons false) else ∅) ∪
      (if a ≤ b then B.2.image (List.cons true) else ∅))

/-- **Correct optimum, including every tied ranking.** The set in each table entry is
nonempty. Its members are exactly the merge words realizing the returned score, and no
valid word has a larger score. Thus each optimum is realized by an actual ordering of the
two chains, not just by a bound on their pairwise support.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.2, p. 218, describes social rankings. The
correctness and all-maximizers statement for the constrained table are proved here. -/
theorem correct (f g : ℕ → ℕ → ℤ) (m n : ℕ) : let A := table f g m n
    A.2.Nonempty ∧ (∀ w z, Merge f g m n w z → z ≤ A.1) ∧
      ∀ w, w ∈ A.2 ↔ Merge f g m n w A.1 := by
  dsimp only
  induction m generalizing n with
  | zero => induction n with
    | zero =>
      rw [table]; refine ⟨by simp, ?_, ?_⟩
      · intro w z h; cases h; rfl
      · intro w; simp only [mem_singleton]; exact ⟨fun h => h ▸ Merge.nil, fun h => by cases h; rfl⟩
    | succ n ih =>
      rw [table]; dsimp only; refine ⟨ih.1.image _, ?_, ?_⟩
      · intro w z h; cases h with | right v => simpa using ih.2.1 _ _ v
      · intro w; constructor
        · rintro h; obtain ⟨v, mem, rfl⟩ := mem_image.mp h
          simpa using (Merge.right ((ih.2.2 v).1 mem))
        · intro h; generalize eq : (table f g 0 n).1=q at h; cases h with
          | @right _ _ v z old =>
            simp only [range_zero, sum_empty, add_zero] at eq
            exact mem_image.mpr ⟨v, (ih.2.2 v).2 (eq.symm ▸ old), rfl⟩
  | succ m im => induction n with
    | zero =>
      obtain ⟨ne, up, ok⟩ := im 0; rw [table]; dsimp only; refine ⟨ne.image _, ?_, ?_⟩
      · intro w z h; cases h with | left v => simpa using up _ _ v
      · intro w; constructor
        · intro h; obtain ⟨v, mem, rfl⟩ := mem_image.mp h; simpa using (Merge.left ((ok v).1 mem))
        · intro h; generalize eq : (table f g m 0).1=q at h; cases h with
          | @left _ _ v z old =>
            simp only [range_zero, sum_empty, add_zero] at eq
            exact mem_image.mpr ⟨v, (ok v).2 (eq.symm ▸ old), rfl⟩
    | succ n ih =>
      obtain ⟨na, ua, wa⟩ := im (n + 1); obtain ⟨nb, ub, wb⟩ := ih
      let A := table f g m (n + 1); let B := table f g (m + 1) n
      let l := ∑ j ∈ range (n + 1), g m j; let r := ∑ i ∈ range (m + 1), f i n
      let a := A.1 + l; let b := B.1 + r
      rw [table]; change ((if b ≤ a then A.2.image (List.cons false) else ∅) ∪
        (if a ≤ b then B.2.image (List.cons true) else ∅)).Nonempty ∧ _
      constructor
      · rcases le_total a b with le|le
        · exact (nb.image _).mono (by rw [ite_eq_left le]; exact subset_union_right)
        · exact (na.image _).mono (by rw [ite_eq_left le]; exact subset_union_left)
      constructor
      · intro w z h; cases h with
        | left v => exact (add_le_add_left (ua _ _ v) _).trans (le_max_left ..)
        | right v => exact (add_le_add_left (ub _ _ v) _).trans (le_max_right ..)
      · intro w; change w ∈ (if b ≤ a then A.2.image (List.cons false) else ∅) ∪
          (if a ≤ b then B.2.image (List.cons true) else ∅) ↔ Merge f g _ _ w (max a b)
        constructor
        · intro h; rcases mem_union.mp h with ha|hb
          · split_ifs at ha with le
            · obtain ⟨v, mem, rfl⟩ := mem_image.mp ha; rw [max_eq_left le]
              exact Merge.left ((wa v).1 mem)
            · simp at ha
          · split_ifs at hb with le
            · obtain ⟨v, mem, rfl⟩ := mem_image.mp hb; rw [max_eq_right le]
              exact Merge.right ((wb v).1 mem)
            · simp at hb
        · intro h; generalize eq : max a b = z at h; cases h with
          | @left _ _ v q hv =>
            have u := ua _ _ hv; change q ≤ A.1 at u; change max a b=q + l at eq
            have le : b ≤ a := by dsimp [a] at *; grind
            have same : q=A.1 := by rw [max_eq_left le] at eq; dsimp [a] at eq; omega
            apply mem_union_left; rw [ite_eq_left le]
            exact mem_image.mpr ⟨v, (wa v).2 (same ▸ hv), rfl⟩
          | @right _ _ v q hv =>
            have u := ub _ _ hv; change q ≤ B.1 at u; change max a b=q + r at eq
            have le : a ≤ b := by dsimp [b] at *; grind
            have same : q=B.1 := by rw [max_eq_right le] at eq; dsimp [b] at eq; omega
            apply mem_union_right; rw [ite_eq_left le]
            exact mem_image.mpr ⟨v, (wb v).2 (same ▸ hv), rfl⟩

/-- **Tie-count recurrence.** For positive lengths, add the two predecessor optimum counts
if the completed scores tie. If not, only the better predecessor contributes. The two
families never overlap, since their last choices come from different chains.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.2, p. 218, concerns ranking rules. The
count of maximizing interleavings is proved here. -/
theorem count (f g : ℕ → ℕ → ℤ) (m n : ℕ) :
    let A := table f g m (n + 1); let B := table f g (m + 1) n
    let a := A.1+∑ j ∈ range (n + 1), g m j; let b := B.1+∑ i ∈ range (m + 1), f i n
    (table f g (m + 1) (n + 1)).2.card =
      (if b ≤ a then A.2.card else 0) + (if a ≤ b then B.2.card else 0) := by
  intro A B a b; rw [table]
  change ((if b ≤ a then A.2.image (List.cons false) else ∅) ∪
    (if a ≤ b then B.2.image (List.cons true) else ∅)).card = _
  have dis : Disjoint (A.2.image (List.cons false)) (B.2.image (List.cons true)) := by
    apply disjoint_left.mpr; intro w h v; obtain ⟨_, _, rfl⟩ := mem_image.mp h
    obtain ⟨_, _, im⟩ := mem_image.mp v; simp at im
  rcases lt_trichotomy a b with lt|eq|gt
  · simp [lt.le, lt.not_ge, card_image_of_injective _ List.cons_injective]
  · simp [eq, card_union_of_disjoint dis, card_image_of_injective _ List.cons_injective]
  · simp [gt.le, gt.not_ge, card_image_of_injective _ List.cons_injective]

end MathlibExt.GameTheory.ChainRankingInterleavings
