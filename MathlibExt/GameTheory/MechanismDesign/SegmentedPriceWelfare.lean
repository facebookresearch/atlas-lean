/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Opposite welfare effects from revenue-equivalent common prices -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SegmentedPriceWelfare

/-- **Revenue and gross surplus in a linear market.** With intercept $a$, a price $p$
sells $q=\max(0,a-p)$ units. Revenue is $pq$ and the value of units delivered is
$aq-q^2/2$, the area under inverse demand. Production costs zero; revenue is a transfer.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.6.2, p. 280, describes fixed
prices. The continuous demand and surplus accounts are defined here. -/
def market (a p : ℝ) : ℝ × ℝ :=
  let q := max 0 (a - p); (p * q, a * q - q ^ 2 / 2)

/-- **Revenue-equivalent common prices need not give the same welfare comparison.** Let
market intercepts satisfy $0<l$ and $2l<H<3l$. Under common pricing the only candidates
are $a=(H+l)/4$ (both markets served) and $b=H/2$ (only the stronger market served).
The first maximizes revenue exactly when $(H+l)^2≥2H^2$ and the second at the reverse
weak inequality. Segmentation permits independent monopoly prices $H/2,l/2$. Moving
to those prices from $a$ destroys $(H-l)^2/16$ of gross surplus; moving from $b$ creates
$3l^2/8$. Thus either sign can arise from the very same revenue-maximizing seller when
the two uniform-price revenues tie. Such a tie is realized by $l=1$, $H=1+\sqrt{2}$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.6.2, p. 280, defines a revenue
benchmark. The two-market maximizers and opposite welfare effects are proved here. -/
theorem comparison (H l : ℝ) (small : 0 < l) (lo : 2 * l < H) (hi : H < 3 * l) :
    let a := (H + l) / 4; let b := H / 2; let c := l / 2
    let R := fun p => (market H p).1 + (market l p).1
    let W := fun p q => (market H p).2 + (market l q).2
    (∀ p≥0, (∀ q≥0, R q ≤ R p) ↔
      (p=a ∧ 2 * H ^ 2 ≤ (H + l) ^ 2) ∨ (p=b ∧ (H + l) ^ 2 ≤ 2 * H ^ 2)) ∧
      (∀ x≥0,∀ y≥0, (market H x).1 + (market l y).1 ≤ (market H b).1 + (market l c).1) ∧
      W a a - W b c=(H - l) ^ 2 / 16 ∧ W b c - W b b=3 * l ^ 2 / 8 ∧
      ∃ h : ℝ, 2<h ∧ h<3 ∧ 2 * h ^ 2=(h + 1) ^ 2 := by
  intro a b c R W
  have hp : 0<H := by linarith
  have al : a<l := by dsimp [a]; linarith
  have lb : l<b := by dsimp [b]; linarith
  have bh : b<H := by dsimp [b]; linarith
  have lc : c<l := by dsimp [c]; linarith
  have ap : 0<a := by dsimp [a]; positivity
  have ra : R a=(H + l) ^ 2 / 8 := by
    dsimp [R, market]; rw [max_eq_right (by linarith), max_eq_right (by linarith)]; dsimp [a]; ring
  have rb : R b=H ^ 2 / 4 := by
    dsimp [R, market]; rw [max_eq_right (by linarith), max_eq_left (by linarith)]; dsimp [b]; ring
  have left p (le : p≤l) : R a - R p=2 * (p - a) ^ 2 := by
    rw [ra]; dsimp [R, market]; rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    dsimp [a]; ring
  have right p (below : l≤p) (above : p≤H) : R b - R p=(p - b) ^ 2 := by
    rw [rb]; dsimp [R, market]; rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    dsimp [b]; ring
  have off p (le : H≤p) : R p=0 := by
    dsimp [R, market]; rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  have upper p : R p ≤ max (R a) (R b) := by
    rcases le_total p l with low|low
    · exact le_trans (by linarith only [left _ low, sq_nonneg (p - a)]) (le_max_left ..)
    · rcases le_total p H with high|high
      · exact le_trans (by linarith only [right _ low high, sq_nonneg (p - b)]) (le_max_right ..)
      · rw [off _ high]; exact le_trans (by rw [rb]; positivity) (le_max_right ..)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p _; constructor
    · intro best; have ma := best a ap.le; have mb := best b (small.trans lb).le
      rcases le_total p l with low|low
      · have eq : p=a := by nlinarith only [left _ low, ma, sq_nonneg (p - a)]
        subst p; exact Or.inl ⟨rfl, by linarith only [ma, mb, ra, rb]⟩
      · rcases le_total p H with high|high
        · have eq : p=b := by nlinarith only [right _ low high, mb, sq_nonneg (p - b)]
          subst p; exact Or.inr ⟨rfl, by linarith only [ma, mb, ra, rb]⟩
        · rw [off _ high, rb] at mb; nlinarith only [mb, sq_pos_of_pos hp]
    · rintro (⟨rfl, h⟩|⟨rfl, h⟩) q _
      · exact (upper _).trans (max_le le_rfl (by linarith only [h, ra, rb]))
      · exact (upper _).trans (max_le (by linarith only [h, ra, rb]) le_rfl)
  · have bound k (kp : 0<k) p : (market k p).1 ≤ (market k (k / 2)).1 := by
      dsimp [market]; rw [max_eq_right (show 0≤k - k / 2 by linarith)]
      rcases le_total p k with le|le
      · rw [max_eq_right (by linarith)]; nlinarith only [sq_nonneg (p - k / 2)]
      · rw [max_eq_left (by linarith)]; nlinarith only [sq_nonneg k]
    intro x _ y _; exact add_le_add (bound _ hp _) (bound _ small _)
  · dsimp [W, market]
    rw [max_eq_right (show 0≤H - a by linarith), max_eq_right (sub_nonneg.mpr al.le),
      max_eq_right (sub_nonneg.mpr bh.le), max_eq_right (sub_nonneg.mpr lc.le)]
    dsimp [a, b, c]; ring
  · dsimp [W, market]
    rw [max_eq_right (sub_nonneg.mpr lc.le), max_eq_left (show l - b ≤ 0 by linarith)]
    dsimp [c]; ring
  · have sq := Real.sq_sqrt (show (0 : ℝ)≤2 by norm_num); have pos := Real.sqrt_nonneg (2 : ℝ)
    refine ⟨1 + Real.sqrt 2, ?_, ?_, ?_⟩ <;> nlinarith

end MathlibExt.GameTheory.SegmentedPriceWelfare
