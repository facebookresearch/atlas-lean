/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Dependence between two optional entrants in a reserve-price auction -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.EntryDependencePremium

/-- **Clearing price after an insertion.** Suppose the incumbent high bid $H$ clears the
reserve and $L≤H$ is the incumbent second price including the reserve floor. With one extra
bid $x$ the new price is the larger of $L$ and the smaller of $H,x$. The updated high bid is
$\max(H,x)$. Exact bid ties do not affect receipts in a market that already clears.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.5.1, p. 242, specifies the price and
reserve rule. The one-entry price notation is defined here. -/
def price (H L x : ℝ) := max L (min H x)

/-- **Sign change in the paired-entry revenue effect.** Write $x≥y$ for two extra bids and
let $L≤H$ be the incumbent clearing price and highest bid. The receipts with both present,
minus the two single-entry receipts, plus $L$, equal
$\max(0,y-H)-\max(0,\min(y,H)-L)$. The effect is positive exactly for $y>2H-L$ and negative
exactly for $L<y<2H-L$. The higher new bid matters only through its ordering relative to
$y$. With $H=L$ the negative region is empty.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.5.1, p. 242, gives the auction price.
The paired-entry identity and its sign thresholds are proved here. -/
theorem contrast (H L x y : ℝ) (market : L ≤ H) (order : y ≤ x) :
    let D := price (max H x) (price H L x) y - price H L x - price H L y + L
    D = max 0 (y - H) - max 0 (min y H - L) ∧ (0 < D ↔ 2 * H - L < y) ∧
      (D < 0 ↔ L < y ∧ y < 2 * H - L) := by
  intro D; dsimp [D, price]; simp only [max_def, min_def]; split_ifs <;> grind

/-- **Full revenue interval at fixed entry probabilities.** Two optional bidders participate
with respective probabilities $p,q∈[0,1]$. With joint participation probability $z$ and
receipts $L,X,Y,Z$ in the four states (neither, first, second, both), the premium over
independent entry is $(z-pq)(Z-X-Y+L)$. Over all joint entry laws of these marginals, every
receipt between the two endpoint revenues is possible. Those endpoints use joint masses
$\max(0,p+q-1)$ and $\min(p,q)$, in either order. Thus independence and perfect positive
association need not favor the seller in the same direction in every clearing market.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.5.1, p. 242, determines receipts
once the entrants are fixed. The dependence premium and attainable interval are proved here. -/
theorem interval (p q L X Y Z : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    let rev := fun z => (1 - p - q + z) * L + (p - z) * X + (q - z) * Y + z * Z
    let ok := fun z => 0 ≤ z ∧ 0 ≤ p - z ∧ 0 ≤ q - z ∧ 0 ≤ 1 - p - q + z
    let lo := max 0 (p + q - 1); let hi := min p q; let d := Z - X - Y + L
    (∀ z, rev z - rev (p * q)=(z - p * q) * d) ∧ rev '' {z | ok z} =
      Set.Icc (min (rev lo) (rev hi)) (max (rev lo) (rev hi)) := by
  intro rev ok lo hi d
  have id (z t : ℝ) : rev z - rev t=(z - t) * d := by dsimp [rev, d]; ring
  have range (z : ℝ) : ok z ↔ lo ≤ z ∧ z ≤ hi := by
    dsimp [ok, lo, hi]; rw [max_le_iff, le_min_iff]; constructor
    · rintro ⟨h₁, h₂, h₃, h₄⟩; exact ⟨⟨h₁, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩; exact ⟨h₁, by linarith, by linarith, by linarith⟩
  have ord : lo ≤ hi := max_le (le_min hp.1 hq.1) (le_min (by linarith [hq.2]) (by linarith [hp.2]))
  refine ⟨fun z => id z _, ?_⟩; ext w; constructor
  · rintro ⟨z, good, rfl⟩; obtain ⟨l, h⟩ := (range z).1 good
    rcases le_total 0 d with pos|neg
    · refine ⟨(min_le_left ..).trans ?_, le_trans ?_ (le_max_right ..)⟩ <;>
        nlinarith [id z lo, id hi z, mul_nonneg (sub_nonneg.mpr l) pos,
          mul_nonneg (sub_nonneg.mpr h) pos]
    · refine ⟨(min_le_right ..).trans ?_, le_trans ?_ (le_max_left ..)⟩ <;>
        nlinarith [id z hi, id lo z, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) neg,
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr l) neg]
  · rintro ⟨wl, wh⟩
    rcases lt_trichotomy d 0 with neg|zero|pos
    · have dec : rev hi ≤ rev lo := by
        nlinarith [id hi lo, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ord) neg.le]
      rw [min_eq_right dec] at wl; rw [max_eq_left dec] at wh
      let delta := (w - rev lo) / d; have z : delta * d=w - rev lo := div_mul_cancel₀ _ neg.ne
      have e : 0 ≤ delta := div_nonneg_of_nonpos (sub_nonpos.mpr wh) neg.le
      have h : delta ≤ hi - lo := (div_le_iff_of_neg neg).2 (by linarith [id hi lo])
      exact ⟨lo + delta, (range _).2 ⟨by linarith, by linarith⟩, by linarith [id (lo + delta) lo]⟩
    · have same : rev hi=rev lo := by nlinarith [id hi lo]
      rw [same, min_self] at wl; rw [same, max_self] at wh
      exact ⟨lo, (range _).2 ⟨le_rfl, ord⟩, le_antisymm wl wh⟩
    · have inc : rev lo ≤ rev hi := by nlinarith [id hi lo, mul_nonneg (sub_nonneg.mpr ord) pos.le]
      rw [min_eq_left inc] at wl; rw [max_eq_right inc] at wh
      let delta := (w - rev lo) / d; have z : delta * d=w - rev lo := div_mul_cancel₀ _ pos.ne'
      have e : 0 ≤ delta := div_nonneg (sub_nonneg.mpr wl) pos.le
      have h : delta ≤ hi - lo := (div_le_iff₀ pos).2 (by linarith [id hi lo])
      exact ⟨lo + delta, (range _).2 ⟨by linarith, by linarith⟩, by linarith [id (lo + delta) lo]⟩

end MathlibExt.GameTheory.EntryDependencePremium
