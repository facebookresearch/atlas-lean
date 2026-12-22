/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Least-change conditionally fair bits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Vadhan tests uniformity
jointly with a public seed. Here a public ticket label and an initial proposed bit are given, and
the optimum is over deterministic repairs of that bit.
-/

@[expose] public section
namespace MathlibExt.Probability.BalancedBitRepairFibers
open Finset
variable {I J : Type*} [DecidableEq I] [Fintype J]

/-- **Edits inside one disclosed label.** Encode the old and repaired one-bit labels by
the sets of tickets on which they output one. Their symmetric mismatch count is the number
of dropped ones plus the number of newly inserted ones. Every ticket has the same mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. The book compares
joint laws with uniform outputs. This objective additionally charges edits to a proposed
deterministic bit. -/
def edits (A B : Finset I) := (A \ B).card+(B \ A).card

/-- **All optimal local replacements.** In a local fiber $S$, demand exactly $k$ ones.
If the old one-set has at least $k$ tickets, keep an arbitrary $k$-subset of it. If it has
too few, retain it and fill the deficit from its complement in the fiber. For a fair bit
conditional on the label choose $2k=|S|$. Odd positive fibers cannot meet that fair quota.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Vadhan defines
statistical uniformity with a disclosed seed. The local repair family is an additional
combinatorial construction. -/
def choices (S A : Finset I) (k : ℕ) :=
  if k ≤ A.card then A.powersetCard k else ((S \ A).powersetCard (k-A.card)).image (A ∪ ·)

open Classical in
/-- **Feasible repair choices exist.** On a finite ticket fiber every quota between zero
and the fiber size has at least one canonical repair. The proof selects the necessary
number of tickets from the appropriate side, including the empty and full quotas.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Vadhan checks joint
uniformity in a seeded experiment. Existence of a minimum-edit deterministic quota repair is
local. -/
theorem attainable (S A : Finset I) (k : ℕ) (sub : A ⊆ S) (cap : k ≤ S.card) :
    (choices S A k).Nonempty := by
  unfold choices; split_ifs with h
  · obtain ⟨T,t,ct⟩ := exists_subset_card_eq h; exact ⟨T,mem_powersetCard.mpr ⟨t,ct⟩⟩
  · have le : k-A.card ≤ (S \ A).card := by rw [card_sdiff_of_subset sub]; omega
    obtain ⟨T,t,ct⟩ := exists_subset_card_eq le
    exact ⟨_,mem_image.mpr ⟨T,mem_powersetCard.mpr ⟨t,ct⟩,rfl⟩⟩

open Classical in
/-- **Sharp edit radius and product count.** Take finitely many fibers $S_j$, in each an
old one-set $A_j \subseteq S_j$, and an arbitrary natural quota $k_j$. For every $j$ and
every $B \subseteq S_j$ with $|B| = k_j$, the number of edits from $A_j$ to $B$ is at least
$\bigl||A_j| - k_j\bigr|$, with equality exactly when $B$ belongs to `choices` $S_j$ $A_j$
$k_j$; this minimum is attained when $k_j \le |S_j|$ (`attainable`). For all quotas, the
number of assignments choosing a member of `choices` $S_j$ $A_j$ $k_j$ in every fiber is the
product over $j$ of $\binom{|A_j|}{k_j}$ when $k_j \le |A_j|$ and of
$\binom{|S_j| - |A_j|}{k_j - |A_j|}$ otherwise; that factor is zero when $k_j > |S_j|$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Definition 6.16 tests
a public label jointly with the output. This result counts nearest exactly balanced assignments
rather than only their existence. -/
theorem repairs (S A : J → Finset I) (k : J → ℕ) (inside : ∀ j, A j ⊆ S j) :
    (∀ j (B : Finset I),B ⊆ S j → B.card=k j →
      (A j).card-k j+(k j-(A j).card) ≤ edits (A j) B ∧
      (edits (A j) B=(A j).card-k j+(k j-(A j).card) ↔ B ∈ choices (S j) (A j) (k j))) ∧
      (Fintype.piFinset (fun j ↦ choices (S j) (A j) (k j))).card=
        ∏ j,if k j ≤ (A j).card then (A j).card.choose (k j) else
          ((S j).card-(A j).card).choose (k j-(A j).card) := by
  classical
  have extn (s a b : Finset I) (h : b ⊆ s) :
      b ∈ ((s \ a).powersetCard (b.card-a.card)).image (a ∪ ·) ↔ a ⊆ b := by
    constructor
    · rintro hb; obtain ⟨t,_,rfl⟩ := mem_image.mp hb; exact subset_union_left
    · intro sub; apply mem_image.mpr
      refine ⟨b \ a,mem_powersetCard.mpr ⟨sdiff_subset_sdiff h Subset.rfl,
        card_sdiff_of_subset sub⟩,?_⟩
      exact union_sdiff_of_subset sub
  constructor
  · intro j B sub size; rw [← size]; unfold edits choices
    have a := card_sdiff_add_card_inter (A j) B; have b := card_sdiff_add_card_inter B (A j)
    rw [inter_comm B (A j)] at b
    have ml := card_le_card (inter_subset_left : A j ∩ B ⊆ A j)
    have mr := card_le_card (inter_subset_right : A j ∩ B ⊆ B)
    constructor; · omega
    split_ifs with h
    · rw [mem_powersetCard]; simp only [and_true]; constructor
      · intro e; have z : (B \ A j).card=0 := by omega
        exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp z)
      · intro e; have z := card_sdiff_of_subset e; have z' := sdiff_eq_empty_iff_subset.mpr e
        rw [z',card_empty]; omega
    · rw [extn (S j) (A j) B sub]; constructor
      · intro e; have z : (A j \ B).card=0 := by omega
        exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp z)
      · intro e; have z := card_sdiff_of_subset e; have z' := sdiff_eq_empty_iff_subset.mpr e
        rw [z',card_empty]; omega
  · rw [Fintype.card_piFinset]; apply prod_congr rfl; intro j _; unfold choices; split_ifs
    · exact card_powersetCard ..
    · rw [card_image_of_injOn,card_powersetCard,card_sdiff_of_subset (inside j)]
      intro T h U u e; ext i; have eq := Finset.ext_iff.mp e i
      simp only [mem_union] at eq; by_cases a : i ∈ A j
      · have m := mem_powersetCard.mp h; have l := mem_powersetCard.mp u
        have nt : i ∉ T := fun t ↦ (mem_sdiff.mp (m.1 t)).2 a
        have nu : i ∉ U := fun t ↦ (mem_sdiff.mp (l.1 t)).2 a
        simp [nt,nu]
      · simpa [a] using eq

end MathlibExt.Probability.BalancedBitRepairFibers
