/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Strict effort incentives with one noisy credit label for a shared project -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ProjectCreditDominance

/-- **Effort gain against a given partner action.** A successful project gives each worker
value $v$. One contributor suffices. Working costs $c$ alone or $d$ alongside the partner.
On success a prize $P$ pays $(P+b)/2$ to the credited person and $(P-b)/2$ to the other,
where $0≤b≤P$. Alone a contributor gets credit with probability $q$; with two contributors
each is credited half the time. There is no prize if both shirk. This is the increment in
a worker's expected payoff from contributing rather than shirking.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.2, p. 94, concerns a jointly
submitted assignment. The noisy credit and success payments are specified here. -/
def advantage (v c d P b q : ℝ) (partner : Bool) :=
  let high := (P + b) / 2; let low := (P - b) / 2
  if partner then v + (high + low) / 2 - d - (v + (1 - q) * high + q * low)
  else v + q * high + (1 - q) * low - c

/-- **Credit precision determines whether a finite prize can induce strict effort.** For
two contributors assume the larger joint-work cost is positive. Let $D$ be the larger such
cost and $L$ the larger solo cost less project value. Dominance means that each worker
strictly prefers contributing against either action of the other. If $q≤1/2$ no admissible
prize and split implement dominance. Otherwise put $h=q-1/2$. At a nonnegative budget
$P$ exactly those spreads $b≤P$ above $\max(D,L-P/2)/h$ work. Some split works precisely
for $P>\max(D/h,L/q)$, including the rule paying the entire prize to the credited worker.
At the threshold no split works: weak effort incentives do not suffice.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.2, p. 94, asks for equilibrium
choices in the original assignment. The credit-limited prize bounds are derived here. -/
theorem prize (v c d V C D q : ℝ) (joint : 0 < max d D) :
    let H := q - 1 / 2; let J := max d D; let L := max (c - v) (C - V)
    let works := fun P b => b ∈ Set.Icc 0 P ∧ ∀ z : Bool,
      0 < advantage v c d P b q z ∧ 0 < advantage V C D P b q z
    (q ≤ 1 / 2 → ∀ P b,¬works P b) ∧
      (1 / 2 < q → (∀ P b, works P b ↔ b ≤ P ∧ max J (L - P / 2) / H < b) ∧
        ∀ P, (∃ b, works P b) ↔ max (J / H) (L / q) < P) := by
  intro H J L works
  have pos : 0 < J := joint
  have test P b : works P b ↔ b ∈ Set.Icc 0 P ∧ J < H * b ∧ L < P / 2 + H * b := by
    dsimp only [works, H, J, L]; rw [Bool.forall_bool]; simp only [advantage, Bool.false_eq_true,
      ite_false, ite_true, max_lt_iff]; constructor
    · rintro ⟨box,⟨l, r⟩,⟨a, b⟩⟩; refine ⟨box,⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [l, r, a, b]
    · rintro ⟨box,⟨l, r⟩, a, b⟩; refine ⟨box,⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [l, r, a, b]
  constructor
  · intro low P b good; obtain ⟨box, win, _⟩ := (test _ _).1 good
    have nh : H ≤ 0 := sub_nonpos.mpr low
    linarith only [win, pos, mul_nonpos_of_nonpos_of_nonneg nh box.1]
  · intro high; have hp : 0 < H := sub_pos.mpr high; have qp : 0 < q := by linarith
    have split P b : works P b ↔ b ≤ P ∧ max J (L - P / 2) / H < b := by
      rw [test, div_lt_iff₀ hp]; constructor
      · rintro ⟨box, j, l⟩; refine ⟨box.2, max_lt ?_ ?_⟩ <;> linarith only [j, l]
      · rintro ⟨cap, bound⟩; obtain ⟨j, l⟩ := max_lt_iff.mp bound
        have bp : 0 < b := pos_of_mul_pos_left (pos.trans j) hp.le
        exact ⟨⟨bp.le, cap⟩, by linarith only [j], by linarith only [l]⟩
    refine ⟨split, ?_⟩; intro P; rw [max_lt_iff, div_lt_iff₀ hp, div_lt_iff₀ qp]
    constructor
    · rintro ⟨b, w⟩; obtain ⟨box, j, l⟩ := (test _ _).1 w
      have le := mul_le_mul_of_nonneg_left box.2 hp.le; dsimp [H] at le j l ⊢
      constructor <;> linarith only [le, j, l]
    · rintro ⟨j, l⟩; refine ⟨P, (test _ _).2 ⟨⟨?_, le_rfl⟩, ?_, ?_⟩⟩
      · exact (pos_of_mul_pos_left (pos.trans j) hp.le).le
      · linarith only [j]
      · dsimp [H]; linarith only [l]

end MathlibExt.GameTheory.ProjectCreditDominance
