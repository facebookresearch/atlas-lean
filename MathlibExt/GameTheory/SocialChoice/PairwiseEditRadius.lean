/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Strict pairwise victory under ballot replacements -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PairwiseEditRadius

open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Signed pairwise majority margin.** On a finite electorate with real nonnegative voter
weights, $S$ is the set ranking a distinguished candidate above one opponent. The margin is
supporting weight minus opposing weight; there are no pairwise abstentions or ties on ballots.
A zero margin does not count as a win.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.5(3), p. 220, defines a Condorcet winner by
pairwise victories. This weighted margin convention is defined here. -/
def margin (w : I → ℝ) (S : Finset I) := 2 * (∑ i ∈ S, w i) - (∑ i, w i)

/-- **Worst replacements in a fixed set of ballots.** Fix the ballots $E$ open to editing; outside
$E$ the comparison must stay unchanged. For a finite electorate with nonnegative voter weights, the
least resulting margin against a given opponent is the original margin minus twice the weight of
original supporters in $E$. The value is attained by some supporter set that agrees with $S$ outside
$E$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.5(3), p. 220, gives the pairwise winner
criterion. The weighted edit formula and its extremal replacement are proved here. -/
theorem worst (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (S E : Finset I) :
    IsLeast {v : ℝ | ∃ Q : Finset I, Q \ E=S \ E ∧ v=margin w Q}
      (margin w S - 2*∑ i ∈ S ∩ E, w i) := by
  have z : (∑ i ∈ S \ E, w i) + (∑ i ∈ S ∩ E, w i)=∑ i ∈ S, w i := by
    have dis : Disjoint (S \ E) (S ∩ E) := disjoint_left.mpr
      (fun _ hi hj => (mem_sdiff.mp hi).2 (mem_inter.mp hj).2)
    rw [← sum_union dis]
    congr 1; ext i; simp
  have eq : margin w (S \ E) = margin w S - 2*∑ i ∈ S ∩ E, w i := by unfold margin; linarith
  rw [← eq]; constructor
  · exact ⟨S \ E, by ext i; simp, rfl⟩
  · rintro _ ⟨Q, same, rfl⟩; have inc : S \ E ⊆ Q := same ▸ sdiff_subset
    have le := sum_le_sum_of_subset_of_nonneg inc (fun i _ _ => hw i); unfold margin; linarith

/-- **Certificate for every opponent and every permitted edit set.** For each opponent record its
original set of voters supporting the candidate over it. For a finite electorate with nonnegative
voter weights, if editable ballots must belong to one of a given family of sets, the following are
equivalent: for every allowed $E$ and every family of supporter sets that agrees with the original
ones outside $E$ (one set per opponent, chosen independently), every margin stays positive; and
every original pairwise margin exceeds twice the editable supporting weight in $E$ for that
opponent. The test permits different edit costs through the choice of allowed sets.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.5(3), p. 220, and Exercise 13.7, p. 231,
discuss the Condorcet winner criterion, not edit budgets. The robustness test is proved here. -/
theorem robust {C : Type*} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (S : C → Finset I)
    (allowed : Set (Finset I)) :
    (∀ E ∈ allowed, ∀ Q : C → Finset I, (∀ c, Q c \ E=S c \ E) → ∀ c, 0 < margin w (Q c)) ↔
      ∀ E ∈ allowed, ∀ c, 2 * (∑ i ∈ S c ∩ E, w i) < margin w (S c) := by
  constructor
  · intro h E ae c; have attained := (worst w hw (S c) E).1
    obtain ⟨Q, same, val⟩ := attained
    let allQ := fun k => S k \ E
    have pos := h E ae allQ (by intro k; ext i; simp [allQ]) c
    have sub : S c \ E ⊆ Q := same ▸ sdiff_subset
    have mo := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hw i)
    dsimp [allQ, margin] at pos; unfold margin at val ⊢; linarith
  · intro h E ae Q same c; have le := (worst w hw (S c) E).2 ⟨Q c, same c, rfl⟩
    linarith [h E ae c]

/-- **Exact unweighted edit count.** With $N$ voters and $s$ supporting one candidate over a
fixed rival, the fewest edits allowing a tie or loss is $\max(0,s-\lfloor N/2\rfloor)$.
When the initial margin is not positive, no edit is necessary. For an odd electorate the first
failure is a strict loss.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.5(3), p. 220, uses pairwise comparisons.
The integer threshold, including initially tied or losing contests, is proved here. -/
theorem edit_count (S : Finset I) :
    IsLeast {k : ℕ | ∃ E : Finset I, E.card=k ∧ 2 * (S \ E).card ≤ Fintype.card I}
      (S.card - Fintype.card I / 2) := by
  let k := S.card - Fintype.card I / 2
  have less : k ≤ S.card := Nat.sub_le ..
  obtain ⟨E, sub, ct⟩ := exists_subset_card_eq less
  refine ⟨⟨E, ct, ?_⟩, ?_⟩
  · have h := card_sdiff_add_card_eq_card sub; dsimp [k] at ct; omega
  · rintro _ ⟨D, rfl, bad⟩
    have h := card_sdiff_add_card_eq_card (inter_subset_left (s₂ := D) (s₁ := S))
    have eq : S \ (S ∩ D)=S \ D := by ext i; simp
    rw [eq] at h; have le := card_le_card (inter_subset_right (s₁ := S) (s₂ := D)); omega

end MathlibExt.GameTheory.PairwiseEditRadius
