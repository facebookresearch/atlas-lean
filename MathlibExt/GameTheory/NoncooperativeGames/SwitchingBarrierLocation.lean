/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Location and price against a switching barrier -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SwitchingBarrierLocation

/-- **Premium paid by the marginal customer at a chosen enrollment.** Customers
are uniform on the unit line and already served at zero price from the left end.
They minimize price plus squared travel distance, paying a further cost $s$ to
switch. An entrant at $y>0$ targets the rightmost fraction $n$. The customer at
$1-n$ is indifferent at the stated premium. A zero premium or no enrollment gives
no receipts; the limiting formula is also used at location zero. The entrant has
zero marginal cost, and may not charge a negative premium.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares an
agent's action with alternatives. The entry market and switching rule are defined here. -/
def quote (s y n : ℝ) := (1 - n) ^ 2 - ((1 - n) - y) ^ 2 - s

/-- **A higher switching barrier moves the entrant out but lowers its optimal price.**
With $0≤s<1$, the unique best positive-sales policy has market share
$N=(2-\sqrt{1+3s})/3$ and location $1-N$. It charges $2N(1-N)$. These choices beat
all other nonnegative-premium policies with location and share in the unit square,
as well as staying out. At any strictly larger cost still below one, the entrant
locates strictly farther from the incumbent and charges a strictly smaller price.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns unilateral
payoff comparisons. The movement in price and location is proved here. -/
theorem entrant :
    let N := fun s : ℝ => (2 - Real.sqrt (1 + 3 * s)) / 3
    let Y := fun s => 1 - N s
    let P := fun s => quote s (Y s) (N s)
    (∀ s ∈ Set.Ico (0 : ℝ) 1, N s ∈ Set.Ioo (0 : ℝ) 1 ∧ Y s ∈ Set.Ioo (0 : ℝ) 1 ∧
      P s=2 * N s * (1 - N s) ∧ 0<N s * P s ∧
      ∀ y n : ℝ, y ∈ Set.Icc 0 1 → n ∈ Set.Icc 0 1 → 0≤quote s y n →
        n * quote s y n≤N s * P s ∧ (n * quote s y n=N s * P s ↔ n=N s ∧ y=Y s)) ∧
      ∀ s t, s ∈ Set.Ico 0 1 → t ∈ Set.Ico 0 1 → s<t → Y s<Y t ∧ P t<P s := by
  intro N Y P
  have info s (hs : s ∈ Set.Ico (0 : ℝ) 1) : 0<N s ∧ N s≤1 / 3 ∧ 3 * (N s) ^ 2 - 4 * N s + 1=s := by
    let r := Real.sqrt (1 + 3 * s); have rr : r ^ 2=1 + 3 * s := Real.sq_sqrt (by linarith [hs.1])
    have rp : 0≤r := Real.sqrt_nonneg _
    have l : 1≤r := by
      by_contra! no
      nlinarith only [rr, hs.1, mul_pos (sub_pos.mpr no)
        (show 0<1 + r by linarith)]
    have u : r<2 := by
      by_contra! no
      nlinarith only [rr, hs.2, mul_nonneg (sub_nonneg.mpr no)
        (show 0≤r + 2 by linarith)]
    change 0<(2 - r) / 3 ∧ (2 - r) / 3≤1 / 3 ∧ _; dsimp [N]; dsimp [r] at rr
    exact ⟨by linarith, by linarith, by nlinarith only [rr]⟩
  have price s (e : 3 * (N s) ^ 2 - 4 * N s + 1=s) : P s=2 * N s * (1 - N s) := by
    dsimp [P, Y, quote]; nlinarith only [e]
  constructor
  · intro s hs; obtain ⟨pos, top, eq⟩ := info s hs; have val := price s eq
    have ppos : 0<P s := by rw [val]; exact mul_pos (by positivity) (by linarith)
    refine ⟨⟨pos, by linarith⟩,⟨by dsimp [Y]; linarith, by dsimp [Y]; linarith⟩,
      val, mul_pos pos ppos, ?_⟩; intro y n _ hn _
    have gap : N s * P s - n * quote s y n=
        (n - N s) ^ 2 * (2 - 2 * N s - n) + n * (y - (1 - n)) ^ 2 := by
      rw [val]; dsimp [quote]; nlinarith only [congrArg (n*·) eq, congrArg (N s*·) eq]
    have pp : 0<2 - 2 * N s - n := by linarith [hn.2]
    have z := mul_nonneg hn.1 (sq_nonneg (y - (1 - n)))
    refine ⟨by nlinarith only [gap, z, mul_nonneg (sq_nonneg (n - N s)) pp.le], ?_, ?_⟩
    · intro tie; have e : n=N s := by
        by_contra ne
        nlinarith only [gap, z, tie, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) pp]
      subst n; refine ⟨rfl, ?_⟩; by_contra ne; change y≠1 - N s at ne
      nlinarith only [gap, tie, mul_pos pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    · rintro ⟨rfl, rfl⟩; rfl
  · intro s t hs ht up; obtain ⟨_, bs, es⟩ := info s hs; obtain ⟨_, bt, et⟩ := info t ht
    have drop : N t<N s := by
      have root := Real.sqrt_lt_sqrt (show 0≤1 + 3 * s by linarith [hs.1])
        (show 1 + 3 * s<1 + 3 * t by linarith)
      dsimp [N]; linarith only [root]
    rw [price _ es, price _ et]; exact ⟨by dsimp [Y]; linarith,
      by nlinarith only [mul_pos (sub_pos.mpr drop) (show 0<1 - N t - N s by linarith)]⟩

end MathlibExt.GameTheory.SwitchingBarrierLocation
