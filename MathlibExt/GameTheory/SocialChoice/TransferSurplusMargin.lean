/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! # Margin support in a surplus-ballot transfer -/

@[expose] public section
namespace MathlibExt.GameTheory.TransferSurplusMargin

/-- **One feasible transfer from a ballot pile.** There are $a$ ballots next favoring
one continuing candidate, $b$ favoring the other, and $e$ with neither among the
remaining choices. Select exactly $s$ distinct ballots from the pile without replacement.
Counts $x,y$ of the two live preferences determine the exhausted count $s-x-y$. A ballot
may go to only one destination. All quantities are integers so a transfer never splits
a ballot between candidates.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.2, p. 217, considers a second
stage of voting. The surplus-pile transfer studied here is defined separately. -/
def possible (a b e s x y : ℤ) := 0 ≤ x ∧ x ≤ a ∧ 0 ≤ y ∧ y ≤ b ∧ 0 ≤ s - x - y ∧ s - x - y ≤ e

/-- **One exhausted ballot removes the parity holes in the attainable margin.** Suppose
the three category sizes are nonnegative and $0≤s≤a+b+e$. The signed change in the
first candidate's lead ranges from $\max(0,s-b-e)-\min(b,s)$ to
$\min(a,s)-\max(0,s-a-e)$. With no exhausted ballots, precisely the integers matching
$s$ in parity in that interval occur. If $e>0$, every integer in it occurs. For a given
change $d$, the admissible numbers of second-candidate ballots are *all* integers from
$\max(0,-d,\lceil(s-e-d)/2\rceil)$ to $\min(b,a-d,\lfloor(s-d)/2\rfloor)$, and the
number of first-candidate ballots is then forced. This includes zero surplus and
transferring the entire pile, when the two margin endpoints can coincide.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.2, p. 217, describes runoff
voting. The exhausted-ballot support and exact transfer-count intervals are derived here. -/
theorem support (a b e s : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e)
    (size : s ∈ Set.Icc 0 (a + b + e)) :
    let L := max 0 (s - b - e) - min b s; let H := min a s - max 0 (s - a - e)
    let lo := fun d : ℤ => max (max 0 (-d)) ((s - e - d + 1) / 2)
    let hi := fun d : ℤ => min (min b (a - d)) ((s - d) / 2)
    (∀ d x y, possible a b e s x y ∧ x - y=d ↔ x=y + d ∧ y ∈ Set.Icc (lo d) (hi d)) ∧
      (∀ d, (∃ x y, possible a b e s x y ∧ x - y=d) ↔ d ∈ Set.Icc L H ∧ (e=0 → (s - d) % 2=0)) ∧
      (∃ x y, possible a b e s x y ∧ x - y=L) ∧ ∃ x y, possible a b e s x y ∧ x - y=H := by
  intro L H lo hi
  obtain ⟨ss, total⟩ := size
  have slice d x y : possible a b e s x y ∧ x - y=d ↔ x=y + d ∧ y ∈ Set.Icc (lo d) (hi d) := by
    simp only [possible, lo, hi, Set.mem_Icc, max_le_iff, le_min_iff]; omega
  refine ⟨slice, ?_, ?_, ?_⟩
  · intro d; constructor
    · rintro ⟨x, y, h, rfl⟩; obtain ⟨n, xcap, m, ycap, z, ex⟩ := h
      dsimp [L, H]; constructor
      · constructor <;> omega
      · omega
    · rintro ⟨⟨l, h⟩, par⟩; refine ⟨lo d + d, lo d, (slice _ _ _).2 ⟨rfl, le_rfl, ?_⟩⟩
      dsimp [L] at l; dsimp [H] at h; dsimp [lo, hi]; omega
  · refine ⟨max 0 (s - b - e), min b s, ?_, rfl⟩; dsimp [possible]; omega
  · refine ⟨min a s, max 0 (s - a - e), ?_, rfl⟩; dsimp [possible]; omega

end MathlibExt.GameTheory.TransferSurplusMargin
