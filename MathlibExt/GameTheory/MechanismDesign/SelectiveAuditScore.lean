/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Repairing a quadratic forecast score under report-dependent settlement -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SelectiveAuditScore

/-- **Expected reward when a report controls the frequency of settlement.** A binary
forecast $x$ is evaluated with probability $1-kx$, independently of the outcome
conditional on the report. Its audited score is $2x-x^2$ on success and $-x^2$ on
failure; an unaudited score is zero. The report-only payment $h(x)$ is added whether
or not an audit occurs. The probability of success is $p$ and payoffs are risk neutral.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, gives a quadratic
scoring rule. The selective settlement and extra payment are defined here. -/
def reward (k : ℝ) (h : ℝ → ℝ) (p x : ℝ) :=
  (1 - k * x) * (p * (2 * x - x ^ 2) + (1 - p) * (-x ^ 2)) + h x

/-- **Positive audit probabilities need not allow any truthful correction.** Let
$0<k<1$ and allow reports and beliefs throughout $[0,1]$. Some report-only payment
makes truth a weak best report at every belief exactly when $k≤1/2$. Throughout that
closed range the cubic rebate $kx^3/3$ even makes truth uniquely optimal. Above it,
no payment function works, without any differentiability, sign or budget restriction.
The obstruction is present despite a strictly positive settlement probability everywhere.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, concerns proper
scores. The audit threshold and truthful repair are proved here. -/
theorem repair (k : ℝ) (slope : k ∈ Set.Ioo 0 1) :
    let I := Set.Icc (0 : ℝ) 1
    let ok := fun h => ∀ p ∈ I,∀ x ∈ I, reward k h p x ≤ reward k h p p
    let bonus := fun x : ℝ => k * x ^ 3 / 3
    (∀ x ∈ I, 0<1 - k * x) ∧ ((∃ h, ok h) ↔ k≤1 / 2) ∧
      (k≤1 / 2 → ∀ p ∈ I,∀ x ∈ I, p≠x → reward k bonus p x < reward k bonus p p) := by
  intro I ok bonus
  have kp := slope.1; have upper := slope.2
  have strict (lim : k≤1 / 2) p (hp : p ∈ I) x (hx : x ∈ I) (ne : p≠x) :
      reward k bonus p x < reward k bonus p p := by
    have sum : p + 2 * x<3 := by
      by_contra! e; apply ne; linarith only [hp.2, hx.2, e]
    have pos : 0<1 - (2 * k / 3) * (p + 2 * x) := by
      nlinarith only [mul_lt_mul_of_pos_left sum kp, lim]
    have fact : reward k bonus p p - reward k bonus p x=
        (p - x) ^ 2 * (1 - (2 * k / 3) * (p + 2 * x)) := by
      dsimp [reward, bonus]; ring
    linarith only [fact, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) pos]
  refine ⟨?_,⟨?_, ?_⟩, strict⟩
  · intro x hx; linarith only [mul_le_mul_of_nonneg_left hx.2 kp.le, upper]
  · rintro ⟨h, truth⟩; by_contra! high
    let z := 1 / (2 * k); have den : 0<2 * k := by linarith
    have zp : 0<z := one_div_pos.mpr den; have zu : z<1 := (div_lt_one den).2 (by linarith)
    have inv : z * (2 * k)=1 := div_mul_cancel₀ _ den.ne'
    have zI : z ∈ I := ⟨zp.le, zu.le⟩; have one : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
    have a := truth z zI 1 one; have b := truth 1 one z zI
    have viol : 0<(1 - z) ^ 2 * (2 * k * (z + 1) - 2) := by
      apply mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr zu.ne'))
      linarith only [inv, high]
    dsimp [reward] at a b; nlinarith only [a, b, viol]
  · intro lim; refine ⟨bonus, ?_⟩; intro p hp x hx
    rcases eq_or_ne p x with rfl|ne
    · exact le_rfl
    · exact (strict lim p hp x hx ne).le

end MathlibExt.GameTheory.SelectiveAuditScore
