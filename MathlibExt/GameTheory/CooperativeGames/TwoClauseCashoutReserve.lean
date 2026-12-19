/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Two preauthorized splits of a cash settlement -/

@[expose] public section
namespace MathlibExt.GameTheory.TwoClauseCashoutReserve

/-- **Acceptance of a cash settlement.** From a pot $P$ the first claimant is paid
$x$ and the other receives the rest. Their respective public minimum amounts in
the realized state are $a,b$. Both must agree, including at their minimum amounts.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares available
payoffs. The reservation amounts and the preauthorized menu are specified here. -/
def accept (a b P x : ℝ) := a≤x ∧ b≤P - x

/-- **Two settlement clauses have a sharp three-state budget certificate.**
In any family of states let $A,B$ be the largest nonnegative reservations of the
first and second claimant, attained in named states. Let $H$ be the largest, also
attained, of $\min(a+B,A+b)$ over state reservations $(a,b)$. A common pot covers
all states using at most two preauthorized cash splits precisely from $H$ upwards.
At any feasible pot $P$, the first payments $A$ and $P-B$ suffice. Restricting
to the three named states already forces the whole bound, even if two arbitrary
new splits may be chosen for them. In contrast, any two states can each have a
separate split at the larger of their required totals.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the payoff
comparison. The two-clause reserve and its certificate are derived here. -/
theorem cover {I : Type*} (a b : I → ℝ) (i j k : I)
    (nn : ∀ s, 0 ≤ a s ∧ 0 ≤ b s) (left : ∀ s, a s ≤ a i) (right : ∀ s, b s ≤ b j)
    (hard : ∀ s, min (a s + b j) (a i + b s) ≤ min (a k + b j) (a i + b k)) :
    let H := min (a k + b j) (a i + b k)
    let legal := fun P x : ℝ => x ∈ Set.Icc 0 P
    let serves := fun P x y s => accept (a s) (b s) P x ∨ accept (a s) (b s) P y
    (∀ P, (∃ x y, legal P x ∧ legal P y ∧ ∀ s, serves P x y s) ↔ H≤P) ∧
      (∀ P, H≤P → legal P (a i) ∧ legal P (P - b j) ∧ ∀ s, serves P (a i) (P - b j) s) ∧
      (∀ P x y, serves P x y i → serves P x y j → serves P x y k → H≤P) ∧
        ∀ s t, let P := max (a s + b s) (a t + b t)
        serves P (a s) (a t) s ∧ serves P (a s) (a t) t := by
  intro H legal serves
  have need P x y (l : serves P x y i) (r : serves P x y j) (m : serves P x y k) : H≤P := by
    have upper : a i≤max x y := l.elim (fun h => h.1.trans (le_max_left ..))
      (fun h => h.1.trans (le_max_right ..))
    have lower : b j≤P - min x y := by
      rcases r with h | h
      · linarith only [h.2, min_le_left x y]
      · linarith only [h.2, min_le_right x y]
    dsimp [H]; rcases le_total x y with o|o
    · rw [max_eq_right o] at upper; rw [min_eq_left o] at lower
      rcases m with h | h
      · exact (min_le_left ..).trans (by linarith only [h.1, lower])
      · exact (min_le_right ..).trans (by linarith only [h.2, upper])
    · rw [max_eq_left o] at upper; rw [min_eq_right o] at lower
      rcases m with h | h
      · exact (min_le_right ..).trans (by linarith only [h.2, upper])
      · exact (min_le_left ..).trans (by linarith only [h.1, lower])
  have give P (ok : H≤P) : legal P (a i) ∧ legal P (P - b j) ∧ ∀ s, serves P (a i) (P - b j) s := by
    have L := (hard i).trans ok; have R := (hard j).trans ok
    have ai : a i≤P := (le_min (by linarith [(nn j).2]) (by linarith [(nn i).2])).trans L
    have bj : b j≤P := (le_min (by linarith [(nn j).1]) (by linarith [(nn i).1, right j])).trans R
    refine ⟨⟨(nn i).1, ai⟩,⟨by linarith, by linarith [(nn j).2]⟩, ?_⟩; intro s
    rcases min_le_iff.mp ((hard s).trans ok) with h | h
    · right; exact ⟨by linarith, by linarith only [right s]⟩
    · left; exact ⟨left s, by linarith⟩
  refine ⟨?_, give, need, ?_⟩
  · intro P; constructor
    · rintro ⟨x, y, _, _, all⟩; exact need P x y (all i) (all j) (all k)
    · intro h; exact ⟨a i, P - b j, give P h⟩
  · intro s t P
    exact ⟨Or.inl ⟨le_rfl, by dsimp [P]; linarith only [le_max_left (a s + b s) (a t + b t)]⟩,
      Or.inr ⟨le_rfl, by dsimp [P]; linarith only [le_max_right (a s + b s) (a t + b t)]⟩⟩

end MathlibExt.GameTheory.TwoClauseCashoutReserve
