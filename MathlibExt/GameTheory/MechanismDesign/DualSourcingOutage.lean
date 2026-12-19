/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Inverting supply failure risks from interior order splits -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DualSourcingOutage

/-- **Cost of a split order.** A unit order is split as $x$ with the first supplier and
$1-x$ with the second. The four exclusive failure outcomes have probabilities $a$ (first
alone), $b$ (second alone), $c$ (both) and the remaining mass (neither). Shortage cost is
one half of squared missing quantity. The quoted first-minus-second unit price is $s$;
a common base procurement cost is dropped. Thus $c$ affects cost levels but not marginal
order incentives. Both complete and partial delivery are covered.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, describes total
value. The two-source procurement and quadratic shortage bill are defined here. -/
def bill (a b c s x : ℝ) := s * x + (a * x ^ 2 + b * (1 - x) ^ 2 + c) / 2

/-- **Two price spreads and one bill recover a delivery law.** Suppose spreads $s<t$
produce interior optimal first-supplier shares $x>y$ in $(0,1)$. Any compatible law has
single-failure sum $D=(t-s)/(x-y)$, second-only mass $B=s+Dx$ and first-only mass
$A=D-B$. Conversely these two masses reproduce the observations whenever both are
nonnegative and their sum is at most one. The both-fail mass ranges over $[0,1-D]$ and
the remainder is the no-failure mass. One expected bill $v$ at the first quote recovers
the both-fail mass as $2(v-sx)-Ax^2-B(1-x)^2$. For a compatible law the optimum at
each observed quote is unique even though the order split alone cannot see the common
outage. The two experiments concern the same normalized unit demand and shortage cost.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, concerns surplus.
The comparison of order splits and the sharp outage-law identification are proved here. -/
theorem identify (s t x y : ℝ) (increase : s < t) (reverse : y < x)
    (intX : x ∈ Set.Ioo (0 : ℝ) 1) (intY : y ∈ Set.Ioo (0 : ℝ) 1) :
    let best := fun a b c p q : ℝ => ∀ z ∈ Set.Icc (0 : ℝ) 1, bill a b c p q ≤ bill a b c p z
    let ok := fun a b c : ℝ => 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c ≤ 1 ∧
      best a b c s x ∧ best a b c t y
    let D := (t - s) / (x - y); let B := s + D * x; let A := D - B
    (∀ a b c, ok a b c ↔ a=A ∧ b=B ∧ 0 ≤ A ∧ 0 ≤ B ∧ c ∈ Set.Icc 0 (1 - D)) ∧
      (∀ a b c, ok a b c → ∀ z, bill a b c s z - bill a b c s x=D * (z - x) ^ 2 / 2) ∧
      ∀ v a b c, ok a b c →
        (bill a b c s x=v ↔ c=2 * (v - s * x) - A * x ^ 2 - B * (1 - x) ^ 2) := by
  intro best ok D B A
  have pos : 0 < D := div_pos (sub_pos.mpr increase) (sub_pos.mpr reverse)
  have denom : D * (x - y)=t - s := div_mul_cancel₀ _ (sub_ne_zero.mpr reverse.ne')
  have diff a b c p q z : bill a b c p z - bill a b c p q=
      (p + (a + b) * q - b) * (z - q) + (a + b) * (z - q) ^ 2 / 2 := by dsimp [bill]; ring
  have interior a b c p q (iq : q ∈ Set.Ioo (0 : ℝ) 1) (na : 0 ≤ a) (nb : 0 ≤ b) :
      best a b c p q ↔ p + (a + b) * q - b=0 := by
    let m := p + (a + b) * q - b; let K := a + b; have nk : 0 ≤ K := add_nonneg na nb
    constructor
    · intro good; by_contra ne; change m ≠ 0 at ne
      let e := min (min q (1 - q)) (|m|/(K + 1))
      have ep : 0 < e :=
        lt_min (lt_min iq.1 (sub_pos.mpr iq.2)) (div_pos (abs_pos.mpr ne) (by linarith))
      have a1 : e ≤ q := (min_le_left ..).trans (min_le_left ..)
      have a2 : e ≤ 1 - q := (min_le_left ..).trans (min_le_right ..)
      have z := (le_div_iff₀ (show 0 < K + 1 by linarith)).1
        (min_le_right (min q (1 - q)) (|m|/(K + 1)))
      change e * (K + 1) ≤ |m| at z
      rcases lt_or_gt_of_ne ne with neg|positive
      · rw [abs_of_neg neg] at z; have h := good (q + e) ⟨by linarith [iq.1], by linarith⟩
        have d := diff a b c p q (q + e); change _=m * (_ - q) + K * (_ - q) ^ 2 / 2 at d
        nlinarith only [h, d, mul_nonneg ep.le (sub_nonneg.mpr z),
          mul_nonneg nk (sq_nonneg e), sq_pos_of_pos ep]
      · rw [abs_of_pos positive] at z; have h := good (q - e) ⟨by linarith, by linarith [iq.2]⟩
        have d := diff a b c p q (q - e); change _=m * (_ - q) + K * (_ - q) ^ 2 / 2 at d
        nlinarith only [h, d, mul_nonneg ep.le (sub_nonneg.mpr z),
          mul_nonneg nk (sq_nonneg e), sq_pos_of_pos ep]
    · intro e z _; have id := diff a b c p q z; rw [e, zero_mul, zero_add] at id
      linarith only [id, mul_nonneg (add_nonneg na nb) (sq_nonneg (z - q))]
  have sum : A + B=D := by dsimp [A]; ring
  have law a b c : ok a b c ↔ a=A ∧ b=B ∧ 0 ≤ A ∧ 0 ≤ B ∧ c ∈ Set.Icc 0 (1 - D) := by
    constructor
    · rintro ⟨na, nb, nc, cap, one, two⟩; have r := (interior a b c s x intX na nb).1 one
      have v := (interior a b c t y intY na nb).1 two
      have eq : a + b=D :=
        mul_right_cancel₀ (sub_ne_zero.mpr reverse.ne') (by linarith only [r, v, denom])
      rw [eq] at r; have eb : b=B := by dsimp [B]; linarith only [r]
      have ea : a=A := by linarith only [eq, eb, sum]
      exact ⟨ea, eb, ea ▸ na, eb ▸ nb, nc, by linarith only [eq, cap]⟩
    · rintro ⟨rfl, rfl, na, nb, nc, cap⟩
      refine ⟨na, nb, nc, by linarith only [sum, cap], (interior _ _ _ _ _ intX na nb).2 ?_,
        (interior _ _ _ _ _ intY na nb).2 ?_⟩ <;> rw [sum] <;> dsimp [B] <;> linarith only [denom]
  refine ⟨law, ?_, ?_⟩
  · intro a b c valid z; obtain ⟨rfl, rfl, _⟩ := (law a b c).1 valid
    rw [diff, sum]; dsimp [B]; ring
  · intro v a b c valid; obtain ⟨rfl, rfl, _⟩ := (law a b c).1 valid
    dsimp [bill]; constructor <;> intro e <;> linarith only [e]

end MathlibExt.GameTheory.DualSourcingOutage
