/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Prices minimizing envy for a fixed three-room assignment -/

@[expose] public section
namespace MathlibExt.GameTheory.ThreeRoomEnvy

/-- **Additive envy comparisons for three rooms.** Each occupant is assigned the room with
its own index. In the order $01,10,02,20,12,21$, let $a,b,c,d,e,f$ be the raw gains from
switching to another room before paying rent. With rents $x,y,z$ the adjusted gain is the
raw gain minus the target-minus-current rent difference. All six must be at most $t$.
Only comparisons among rooms are tested; there is no outside option or floor on rents.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 17.2.1, p. 301, uses utility-maximizing
demand and an outside option. The additive fixed-assignment comparison is defined here. -/
def Supports (a b c d e f t x y z : ℝ) : Prop :=
  a - (y - x) ≤ t ∧ b - (x - y) ≤ t ∧ c - (z - x) ≤ t ∧ d - (x - z) ≤ t ∧
    e - (z - y) ≤ t ∧ f - (y - z) ≤ t

/-- **Cycle tests with an explicit price vector.** For six directed raw gains and arbitrary
real tolerance $t$, supporting rents exist at any specified total rent $R$ exactly when all
three two-cycle means and both three-cycle means are at most $t$. Rents may be negative.
Subtract $t$ from every gain. Relative to room zero, the other rents can be chosen as the
largest adjusted gains along the direct path or the path through the third room.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 17.2.1, p. 301, states the demand
comparisons. This cycle characterization for additive envy and its prices are proved here. -/
theorem cycles (a b c d e f t R : ℝ) :
    (∃ x y z, x + y + z=R ∧ Supports a b c d e f t x y z) ↔
      a + b ≤ 2 * t ∧ c + d ≤ 2 * t ∧ e + f ≤ 2 * t ∧ a + e + d ≤ 3 * t ∧ c + f + b ≤ 3 * t := by
  constructor
  · rintro ⟨x, y, z, _, h⟩; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    let y := max (a - t) (c + f - 2 * t); let z := max (c - t) (a + e - 2 * t)
    let x := (R - y - z) / 3
    refine ⟨x, x + y, x + z, by dsimp [x]; ring, ?_⟩
    unfold Supports; dsimp only [x, y, z]; simp only [max_def]; split_ifs <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Exact minimum envy tolerance.** With arbitrary real valuations, a fixed three-room
assignment and any real total rent, the smallest nonnegative tolerance equals the maximum
of zero and the five directed cycle means. In particular, adding a constant to the total
rent does not change this optimum. Positive cycles are the only obstructions to zero envy.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 17.2.1, p. 301, gives the exact utility
comparisons. The sharp value for this three-room relaxation is proved here. -/
theorem minimum (a b c d e f R : ℝ) :
    IsLeast {t : ℝ | 0 ≤ t ∧ ∃ x y z, x + y + z=R ∧ Supports a b c d e f t x y z}
      (max 0 (max ((a + b) / 2) (max ((c + d) / 2) (max ((e + f) / 2)
        (max ((a + e + d) / 3) ((c + f + b) / 3)))))) := by
  let T := max 0 (max ((a + b) / 2) (max ((c + d) / 2) (max ((e + f) / 2)
        (max ((a + e + d) / 3) ((c + f + b) / 3)))))
  have bound (t : ℝ) : T ≤ t ↔ 0 ≤ t ∧ a + b ≤ 2 * t ∧ c + d ≤ 2 * t ∧ e + f ≤ 2 * t ∧
      a + e + d ≤ 3 * t ∧ c + f + b ≤ 3 * t := by
    dsimp [T]; simp only [max_le_iff]; constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;>
      exact ⟨h1, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨nn, h⟩ := (bound T).1 le_rfl; refine ⟨⟨nn, (cycles ..).2 h⟩, ?_⟩
  rintro t ⟨nonneg, prices⟩; exact (bound t).2 ⟨nonneg, (cycles ..).1 prices⟩

end MathlibExt.GameTheory.ThreeRoomEnvy
