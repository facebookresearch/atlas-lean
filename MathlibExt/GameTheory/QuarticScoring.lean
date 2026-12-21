/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A strictly proper binary score with fourth-order regret -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.QuarticScoring

/-- **Binary tangent score with a flat center.** A forecast $q$ earns the tangent value at the
realized binary outcome for the potential $(q-1/2)^4+a q^2$. Taking expectation under a true
success probability $p$ gives the tangent evaluated at $p$. Both arguments may be endpoints.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 16.3.5 and equation (16.7), p. 295, build a
proper score from a convex potential by this tangent construction; here the potential is
$\varphi(q)=(q-1/2)^4+aq^2$ on the first coordinate. This polynomial family is defined here. -/
def score (a q : ℝ) (b : Bool) : ℝ :=
  (q - 1 / 2) ^ 4 + a * q ^ 2 + (4 * (q - 1 / 2) ^ 3 + 2 * a * q) * ((if b then 1 else 0) - q)

/-- **Truth-telling advantage.** With true event probability $p$, compare the expected binary
score from the true report to that from a possibly different report $q$. The polynomial
formula also makes sense for real inputs outside the probability interval.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §16.3.2, p. 293, compares expected scores from
possible reports. This regret for the particular tangent-score family is defined here. -/
def regret (a p q : ℝ) :=
  p * (score a p true - score a q true) + (1 - p) * (score a p false - score a q false)

/-- **Sharp quartic calibration.** If $a≥0$, the advantage of the true report is at least
$a(p-q)^2+(p-q)^4/3$. Equality holds precisely at a truthful report or when $p+2q=3/2$.
On distinct reports the advantage is positive even at $a=0$, although the quartic potential
has zero second derivative at its midpoint. The identity and inequalities hold on all reals.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 16.3.5, p. 295, and its proof show that the
advantage of the true report for such a tangent score is the gap
$\varphi(p)-\varphi(q)-(p-q)\varphi'(q)$, and Remark 16.3.6, p. 295, gives strict propriety
from a strictly convex potential, which covers strictness for $a\ge0$. The explicit expansion
of the gap, its quartic lower bound and the equality cases are derived here. -/
theorem calibration (a p q : ℝ) (ha : 0 ≤ a) :
    let d := p - q
    regret a p q = a * d ^ 2 + d ^ 4 / 3 + 6 * d ^ 2 * (q - 1 / 2 + d / 3) ^ 2 ∧
    a * d ^ 2 + d ^ 4 / 3 ≤ regret a p q ∧
    (regret a p q = a * d ^ 2 + d ^ 4 / 3 ↔ p=q ∨ p + 2 * q=3 / 2) ∧
    (0 < regret a p q ↔ p ≠ q) := by
  intro d
  have idn : regret a p q = a * d ^ 2 + d ^ 4 / 3 + 6 * d ^ 2 * (q - 1 / 2 + d / 3) ^ 2 := by
    dsimp [regret, score, d]; ring
  have low : a * d ^ 2 + d ^ 4 / 3 ≤ regret a p q := by
    rw [idn]; exact le_add_of_nonneg_right (by positivity)
  refine ⟨idn, low, ?_, ?_⟩
  · constructor
    · intro eq; rw [idn] at eq
      have z : 6 * d ^ 2 * (q - 1 / 2 + d / 3) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp z with h | h
      · left; have : d = 0 := by rcases mul_eq_zero.mp h with k|k <;> nlinarith [sq_nonneg d]
        dsimp [d] at this; linarith
      · right; have : q - 1 / 2 + d / 3 = 0 := by simpa using h
        dsimp [d] at this; linarith
    · rintro (rfl|h)
      · simp [regret, d]
      · have : q - 1 / 2 + d / 3 = 0 := by dsimp [d]; linarith
        rw [idn, this]; ring
  · constructor
    · rintro hp rfl; simp [regret] at hp
    · intro neq; have : d ≠ 0 := sub_ne_zero.mpr neq
      have h4 : 0 < d ^ 4 := by positivity
      nlinarith [mul_nonneg ha (sq_nonneg d)]

/-- **Best constants on the probability interval.** For every nonnegative $a$, the largest
uniform fourth-order coefficient after subtracting the quadratic $a(p-q)^2$ is $1/3$.
The largest uniform quadratic coefficient for the full regret is exactly $a$. Thus the flat
quartic score is strictly proper without any positive quadratic calibration constant.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Proposition 16.3.1 and Remark 16.3.2, p. 294, treat
qualitative propriety. These optimal quantitative constants on $[0,1]$ are proved here. -/
theorem sharp_constants (a : ℝ) (ha : 0 ≤ a) :
    IsGreatest {c : ℝ | ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc (0 : ℝ) 1,
      a * (p - q) ^ 2 + c * (p - q) ^ 4 ≤ regret a p q} (1 / 3) ∧
    IsGreatest {c : ℝ | ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc (0 : ℝ) 1,
      c * (p - q) ^ 2 ≤ regret a p q} a := by
  constructor
  · constructor
    · intro p _ q _; linarith [(calibration a p q ha).2.1]
    · intro c hc; have h := hc 1 (by constructor <;> norm_num) (1 / 4) (by constructor <;> norm_num)
      dsimp [regret, score] at h; linarith
  · constructor
    · intro p _ q _; nlinarith [(calibration a p q ha).2.1, sq_nonneg ((p - q) ^ 2)]
    · intro c hc; by_contra! bad
      let t := min (1 / 8 : ℝ) ((c - a) / 10)
      have ht : 0 < t := lt_min (by norm_num) (by linarith)
      have h1 : t ≤ 1 / 8 := min_le_left ..
      have h2 : t ≤ (c - a) / 10 := min_le_right ..
      have hp : 1 / 2 + 2 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hq : 1 / 2 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have h := hc _ hp _ hq
      have e : regret a (1 / 2 + 2 * t) (1 / 2 - t) = a * (3 * t) ^ 2 + 27 * t ^ 4 := by
        dsimp [regret, score]; ring
      rw [e] at h
      have z : (c - a - 3 * t ^ 2) * t ^ 2 ≤ 0 := by nlinarith only [h]
      have pos : 0 < c - a - 3 * t ^ 2 := by
        nlinarith [mul_nonneg ht.le (show 0 ≤ 1 - t by linarith)]
      exact (mul_pos pos (sq_pos_of_pos ht)).not_ge z

end MathlibExt.GameTheory.QuarticScoring
