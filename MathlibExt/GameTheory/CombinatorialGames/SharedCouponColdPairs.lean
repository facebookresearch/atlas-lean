/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-! # An invisible half of the coupon eligibility table in a two-heap game -/

@[expose] public section
namespace MathlibExt.GameTheory.SharedCouponColdPairs

/-- **Losing positions for two heaps with an equal-size clearing coupon.** An ordinary
move shrinks exactly one heap to any smaller natural size. When the two sizes are the
same positive eligible number, the player can instead clear both to zero. A player with
no legal move loses. Clearing both is an immediate win and is never available at zero.
Thus a position is cold if it offers neither the joint clear nor a move to a cold pair.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 6.1.1, p. 114, uses normal-play heap
removal. The two-heap moves and shared clearing coupon are defined here. -/
def cold (coupon : ℕ → Prop) (x y : ℕ) : Prop :=
  (¬(x=y ∧ 0<x ∧ coupon x)) ∧ (∀ a<x,¬cold coupon a y) ∧ ∀ b<y,¬cold coupon x b
termination_by x + y

/-- **All coupon schedules giving a fixed table of losses form an explicit family.**
Start with an involution $f$ fixing zero and exchanging only adjacent positive sizes
(or fixing them), with at least one genuine swap. The complete cold table is
exactly the graph $y=f(x)$ if and only if
each left end of an exchanged pair is eligible for clearing and no positive fixed point
is eligible. The coupon status at *every right end* can be changed independently without
altering the outcome at any pair of heap sizes. Conversely every full outcome table of
this specified form reveals all left-end and positive-fixed-point entries.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 6.1.1, p. 114, concerns taking chips.
The inverse from cold positions to all compatible eligibility schedules is proved here. -/
theorem inverse (f : ℕ → ℕ) (origin : f 0 = 0) (flip : Function.Involutive f)
    (near : ∀ i, f i ≤ i + 1) (t : ℕ) (swap : t < f t) :
    let fits := fun (c : ℕ → Prop) => ∀ x y, cold c x y ↔ y=f x
    (∀ coupon : ℕ → Prop, fits coupon ↔ (∀ i, i < f i → coupon i) ∧
      (∀ i, 0 < i → f i=i → ¬coupon i)) ∧
      ∃ c d : ℕ → Prop, fits c ∧ fits d ∧ ¬c (f t) ∧ d (f t) ∧ ∀ j, j≠f t → (c j ↔ d j) := by
  intro fits
  have rev x y : y=f x ↔ x=f y := by
    constructor <;> intro h
    · rw [h, flip]
    · rw [h, flip]
  have rule coupon : fits coupon ↔
      (∀ i, i < f i → coupon i) ∧ (∀ i, 0 < i → f i=i → ¬coupon i) := by
    constructor
    · intro table; constructor
      · intro i rise; have pos : 0 < i := by
          by_contra! no; have e : i=0 := by omega
          subst i; omega
        by_contra no; have empty : cold coupon i i := by
          rw [cold]; refine ⟨by simp [no], ?_, ?_⟩
          · intro a ai hit; have eq := (rev a i).1 ((table _ _).1 hit); omega
          · intro b bi hit; have eq := (table _ _).1 hit; omega
        have eq := (table _ _).1 empty; omega
      · intro i pos fixed on; have hit := (table i i).2 fixed.symm
        rw [cold] at hit; exact hit.1 ⟨rfl, pos, on⟩
    · rintro ⟨left, fixed⟩
      have solve (k : ℕ) : ∀ x y, x + y=k → (cold coupon x y ↔ y=f x) := by
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro x y size; rw [cold]; constructor
          · rintro ⟨off, one, two⟩; by_contra ne
            have high : y≤f x := by
              by_contra! low; exact two _ low ((ih (x + f x) (by omega) x (f x) rfl).2 rfl)
            have high' : x≤f y := by
              by_contra! low
              exact one _ low ((ih (f y + y) (by omega) (f y) y rfl).2 (flip y).symm)
            have neq := (rev x y).not.mp ne
            have eq : x=y := by have a := near x; have b := near y; omega
            subst y; have rise : x < f x := by omega
            have positive : 0<x := by
              by_contra! no; have z : x=0 := by omega
              rw [z, origin] at rise; omega
            exact off ⟨rfl, positive, left x rise⟩
          · intro yy; refine ⟨?_, ?_, ?_⟩
            · rintro ⟨eq, pos, on⟩; exact fixed x pos (yy.symm.trans eq.symm) on
            · intro a smaller hit; have ay := (ih (a + y) (by omega) a y rfl).1 hit
              have eq := flip.injective (ay.symm.trans yy); omega
            · intro b smaller hit; have byy := (ih (x + b) (by omega) x b rfl).1 hit; omega
      exact fun x y => solve (x + y) x y rfl
  let c := fun i => i < f i; let d := fun i => c i ∨ i=f t
  have right : ¬c (f t) := by dsimp [c]; rw [flip]; omega
  have fc : fits c := (rule c).2 ⟨fun _ h => h, fun i _ eq => by dsimp [c]; rw [eq]; omega⟩
  have fd : fits d := by
    refine (rule d).2 ⟨fun _ h => Or.inl h, ?_⟩
    intro i _ fixed; rintro (h|eq)
    · dsimp [c] at h; omega
    · subst i; rw [flip] at fixed; omega
  exact ⟨rule, c, d, fc, fd, right, Or.inr rfl, fun j ne => by simp [d, ne]⟩

end MathlibExt.GameTheory.SharedCouponColdPairs
