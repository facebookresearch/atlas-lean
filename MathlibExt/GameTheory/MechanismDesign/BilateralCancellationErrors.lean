/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # The two errors of a cancelable supply agreement -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BilateralCancellationErrors

/-- **Decision errors of a two-sided cancellation contract.** Buyer value and seller
cost are independent uniform observations on the unit square. Delivery occurs if
cost is at most $u$ and value is at least $l$, with $0≤l≤u≤1$. The first error is
the probability of delivery when value is below cost. The second is the probability
of cancellation when value exceeds cost. The two coordinates below are the areas
of those regions, not the amount of monetary loss within them.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares available
choices. The participation rectangle and the two error criteria are specified here. -/
def errors (u l : ℝ) : ℝ × ℝ := ((u - l) ^ 2 / 2, ((1 - u) ^ 2 + l ^ 2) / 2)

/-- **When only the seller should post a cancellation penalty.** Fix a price $p$ in
$[0,1/2]$. Allow nonnegative exit penalties: the seller delivers up to cost $u≥p$,
and the buyer accepts down to value $l≤p$. Both cutoffs are in the unit interval.
For a maximum wasteful-delivery probability $t²/2$, $0≤t≤1$, put
$U=\min(p+t,(1+t)/2)$. The unique best cutoffs for avoiding missed gains are
$U$ and $U-t$. The minimum missed-trade probability is
$((1-t)²+\max(0,1-2p-t)²)/4$. Thus the buyer's penalty is zero exactly when
$t≤1-2p$. Above that boundary the optimal cutoffs are independent of the price,
even though the two penalties still depend on it.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns payoff
comparisons. The constrained error frontier and one-sided fee regime are derived here. -/
theorem frontier (p t : ℝ) (price : p ∈ Set.Icc 0 (1 / 2)) (tol : t ∈ Set.Icc 0 1) :
    let U := fun g : ℝ => min (p + g) ((1 + g) / 2)
    let M := fun g : ℝ => ((1 - g) ^ 2 + (max 0 (1 - 2 * p - g)) ^ 2) / 4
    let legal := fun u l : ℝ => 0≤l ∧ l≤p ∧ p≤u ∧ u≤1 ∧ (errors u l).1≤t ^ 2 / 2
    legal (U t) (U t - t) ∧ (errors (U t) (U t - t)).2=M t ∧
      (∀ u l, legal u l → M t≤(errors u l).2 ∧ ((errors u l).2=M t ↔ u=U t ∧ l=U t - t)) ∧
        (U t - t=p ↔ t≤1 - 2 * p) := by
  intro U M legal; have pn := price.1; have ph := price.2
  have sectionCost g (gn : 0≤g) (gu : g≤1) :
      0≤U g - g ∧ U g - g≤p ∧ p≤U g ∧ U g≤1 ∧ (errors (U g) (U g - g)).2=M g := by
    dsimp [U, M, errors]; by_cases h : p + g≤(1 + g) / 2
    · rw [min_eq_left h, max_eq_right (by linarith)]
      exact ⟨by linarith, by linarith, by linarith, by linarith, by ring⟩
    · rw [min_eq_right (le_of_not_ge h), max_eq_left (by linarith)]
      exact ⟨by linarith, by linarith, by linarith, by linarith, by ring⟩
  have fall x y (lt : x<y) (yu : y≤1) : M y<M x := by
    have a := mul_pos (sub_pos.mpr lt) (show 0<2 - x - y by linarith)
    have m : max 0 (1 - 2 * p - y)≤max 0 (1 - 2 * p - x) := max_le_max_left _ (by linarith)
    have sq := mul_self_le_mul_self (le_max_left ..) m; dsimp [M]; nlinarith only [a, sq]
  obtain ⟨lo, lp, pu, hi, eq⟩ := sectionCost t tol.1 tol.2
  refine ⟨⟨lo, lp, pu, hi, by dsimp [errors]; apply le_of_eq; ring⟩, eq, ?_, ?_⟩
  · intro u l ⟨ln, low, high, uu, allow⟩; let g := u - l
    have gn : 0≤g := by dsimp [g]; linarith
    have gt : g≤t := by
      by_contra! no; dsimp [errors] at allow; change g ^ 2 / 2≤t ^ 2 / 2 at allow
      nlinarith only [allow, mul_pos (sub_pos.mpr no) (show 0<g + t by linarith [tol.1])]
    have upper : u≤p + g := by dsimp [g]; linarith
    have offset : 0≤(u - U g) * (2 * U g - (1 + g)) := by
      dsimp [U]; rcases le_total (p + g) ((1 + g) / 2) with a|b
      · rw [min_eq_left a]; apply mul_nonneg_of_nonpos_of_nonpos <;> linarith
      · rw [min_eq_right b]; nlinarith
    have E := (sectionCost g gn (gt.trans tol.2)).2.2.2.2
    have sep : (errors u l).2 - M g=(u - U g) ^ 2 + (u - U g) * (2 * U g - (1 + g)) := by
      rw [← E]; dsimp only [errors, g]; ring
    have bound : M g≤(errors u l).2 := by nlinarith only [sep, sq_nonneg (u - U g), offset]
    rcases eq_or_lt_of_le gt with same|lt
    · rw [← same]; refine ⟨bound, ?_, ?_⟩
      · intro hit; have x : u=U g := by
          by_contra ne; nlinarith only [hit, sep, offset, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
        exact ⟨x, by dsimp [g] at *; linarith only [x]⟩
      · rintro ⟨x, y⟩; rwa [x, y]
    · have strict := (fall g t lt tol.2).trans_le bound
      refine ⟨strict.le, iff_of_false strict.ne' ?_⟩; rintro ⟨x, y⟩
      dsimp [g] at lt; linarith only [lt, x, y]
  · dsimp [U]; by_cases low : p + t≤(1 + t) / 2
    · rw [min_eq_left low]; constructor <;> intro h <;> linarith
    · rw [min_eq_right (le_of_not_ge low)]; constructor <;> intro h <;> linarith

end MathlibExt.GameTheory.BilateralCancellationErrors
