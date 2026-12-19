/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

/-! # Buying visits for three simultaneous referenda -/

@[expose] public section
namespace MathlibExt.GameTheory.JointReferendumCanvass

/-- **A successful campaign of exactly $k$ visits.** There are three issues. Each
available voter already supports exactly one; a single visit converts its other
two votes. Write $A,B,C$ for the counts initially supporting each named issue and
$a,b,c$ for the extra affirmative votes needed. A voter is visited at most once.
No assignment or fractional splitting of a visit between issues is permitted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Chapter 13, p. 216, introduces binary majority
votes. The persuasion opportunities and visits are defined here. -/
def serves (A B C a b c k : ℕ) := ∃ x y z : ℕ, x ≤ A ∧ y ≤ B ∧ z ≤ C ∧
  x + y + z=k ∧ a≤y + z ∧ b≤x + z ∧ c≤x + y

private theorem pack (A B C a b c k : ℕ) (big : a ≤ k ∧ b ≤ k ∧ c ≤ k)
    (cover : k ≤ min A (k - a) + min B (k - b) + min C (k - c)) : serves A B C a b c k := by
  let x := min k (min A (k - a)); let y := min (k - x) (min B (k - b)); let z := k - x - y
  have xc : x≤min A (k - a) := min_le_right ..; have yc : y≤min B (k - b) := min_le_right ..
  have zc : z≤min C (k - c) := by dsimp only [z, y, x]; omega
  have sz : x + y + z=k := by dsimp only [z, y, x]; omega
  have one := xc.trans (min_le_right A (k - a)); have two := yc.trans (min_le_right B (k - b))
  have three := zc.trans (min_le_right C (k - c))
  exact ⟨x, y, z, xc.trans (min_le_left ..), yc.trans (min_le_left ..), zc.trans (min_le_left ..),
    sz, by omega, by omega, by omega⟩

-- For `h ≥ 1` the roster `2h, 2h, 0` below needs a third more visits than the second.
/-- **The bill for a joint campaign includes three overlap shortages.** Write $A,B,C$
for the numbers of available voters supporting the first, second and third issue, and
$a,b,c$ for the extra affirmative votes each of these issues needs. A campaign of exactly $k$
visits (each voter at most once) succeeds if and only if $a\le B+C$, $b\le A+C$, $c\le A+B$ and
$K\le k\le A+B+C$. Here the bill $K$ is the maximum of $a$, $b$, $c$,
$\lceil (a+b+c)/2\rceil$ and the truncated differences $a+b-C$, $a+c-B$, $b+c-A$ (zero when
negative); the voters counted by $C$ are the only ones whose visit adds a vote to both the
first and the second issue, and likewise for the other pairs. So no campaign size succeeds
when one of the three inequalities fails, and when all three hold, $K$ is the least size of a
successful campaign. For every natural number $h$ and deficits $2h$ on all three issues, the
least bill is $4h$ for the available roster $2h,2h,0$ and $3h$ for the roster $h,h,h$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Chapter 13, p. 216, describes binary decisions.
The simultaneous campaign bill and its sharp examples are derived here. -/
theorem bill (A B C a b c : ℕ) : let ready := a≤B + C ∧ b≤A + C ∧ c≤A + B
    let K := max (max (max a b) c)
      (max ((a + b + c + 1) / 2) (max (a + b - C) (max (a + c - B) (b + c - A))))
    (∀ k, serves A B C a b c k ↔ ready ∧ K≤k ∧ k≤A + B + C) ∧
      (ready → IsLeast {k | serves A B C a b c k} K) ∧
      ∀ h : ℕ, IsLeast {k | serves (2 * h) (2 * h) 0 (2 * h) (2 * h) (2 * h) k} (4 * h) ∧
        IsLeast {k | serves h h h (2 * h) (2 * h) (2 * h) k} (3 * h) := by
  intro ready K
  have test k : serves A B C a b c k ↔ ready ∧ K≤k ∧ k≤A + B + C := by
    constructor
    · rintro ⟨x, y, z, xa, yb, zc, total, ha, hb, hc⟩
      dsimp only [ready, K]; omega
    · rintro ⟨sizes, lo, hi⟩; obtain ⟨ha, hb, hc⟩ := sizes
      dsimp only [K] at lo
      simp only [max_le_iff] at lo
      apply pack
      · exact ⟨lo.1.1.1, lo.1.1.2, lo.1.2⟩
      · omega
  refine ⟨test, ?_, ?_⟩
  · intro h; have all : serves A B C a b c (A + B + C) := ⟨A, B, C, le_rfl, le_rfl, le_rfl, rfl, by
        dsimp only [ready] at h; omega⟩
    exact ⟨(test K).2 ⟨h, le_rfl, ((test _).1 all).2.1⟩, fun k hk => ((test k).1 hk).2.1⟩
  · intro h; constructor
    · refine ⟨⟨2 * h, 2 * h, 0, le_rfl, le_rfl, le_rfl, by omega⟩, ?_⟩
      rintro _ ⟨x, y, z, _, _, zz, total, ha, hb, _⟩; omega
    · refine ⟨⟨h, h, h, le_rfl, le_rfl, le_rfl, by omega⟩, ?_⟩
      rintro _ ⟨x, y, z, _, _, _, total, ha, hb, hc⟩; omega

end MathlibExt.GameTheory.JointReferendumCanvass
