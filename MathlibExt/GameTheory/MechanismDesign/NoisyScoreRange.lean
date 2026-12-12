/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Bounded quadratic rewards with an imperfectly observed binary label -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.NoisyScoreRange

/-- **Expected payment for the recorded bit.** For true success probability $p$ the recorded
bit is one with probability $a+(b-a)p$. The false positive rate is $a$, and $b$ is the
probability of recording one after a true success. A report $q$ earns $F(q)$ on recorded
zero and $G(q)$ on recorded one. No report can affect the recording channel.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §16.3.2, p. 294, describes the binary quadratic
rule following Remark 16.3.2. The noisy-label payment model is defined here. -/
def reward (a b : ℝ) (F G : ℝ → ℝ) (p q : ℝ) :=
  (1 - (a + (b - a) * p)) * F q + (a + (b - a) * p) * G q

/-- **All scores with a specified quadratic regret.** Suppose $0≤a<b≤1$. The true report
beats each competing report by exactly $k(p-q)^2$ in expectation for every $p,q∈[0,1]$
if and only if the two observed-bit rewards, up to separate report-independent constants,
are $F(q)-F(0)=k[-2aq/(b-a)-q^2]$ and $G(q)-G(0)=k[2(1-a)q/(b-a)-q^2]$. No smoothness
assumption is made on the reward functions. A positive scale therefore gives strict
elicitation of the clean probability rather than of the distorted one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, the example after Remark 16.3.2, p. 294, gives
a binary quadratic reward. The channel-specific uniqueness criterion is proved here. -/
theorem form (a b k : ℝ) (ab : a < b) (F G : ℝ → ℝ) : let D := b - a
    (∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc (0 : ℝ) 1,
      reward a b F G p p - reward a b F G p q = k * (p - q) ^ 2) ↔
      ∀ q ∈ Set.Icc (0 : ℝ) 1, F q=F 0 + k * (-2 * a * q / D - q ^ 2) ∧
        G q=G 0 + k * (2 * (1 - a) * q / D - q ^ 2) := by
  intro D; have pos : 0 < D := sub_pos.mpr ab
  constructor
  · intro h q hq; have u := h 0 (by simp) q hq; have v := h 1 (by simp) q hq
    have w := h 1 (by simp) 0 (by simp); dsimp [reward] at u v w
    have X : (1 - a) * (F q - F 0) + a * (G q - G 0) = -k * q ^ 2 := by linarith
    have Y : (1 - b) * (F q - F 0) + b * (G q - G 0) = k * (2 * q - q ^ 2) := by linarith
    constructor
    · field_simp [pos.ne']; dsimp [D]; nlinarith [congrArg (b * ·) X, congrArg (a * ·) Y]
    · field_simp [pos.ne']; dsimp [D]
      nlinarith [congrArg ((1 - a) * ·) Y, congrArg ((1 - b) * ·) X]
  · intro h p hp q hq; dsimp [reward]; rw [(h p hp).1, (h p hp).2, (h q hq).1, (h q hq).2]
    field_simp [pos.ne']; dsimp [D]; ring

/-- **Sharp scale with unit-range payments.** For $0≤a<b≤1$ and $k≥0$, exact quadratic
regret at scale $k$ is possible with both observed-outcome rewards always between zero and
one exactly when $k(a+b)≤b-a$ and $k(2-a-b)≤b-a$. Thus the largest scale is
$(b-a)/\max(a+b,2-a-b)$. Constants may differ between the recorded outcomes, but a larger
scale cannot be obtained by shifting either score. Both tests include equality.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §16.3.2, p. 294, gives the clean quadratic rule.
The bounded-payment scale and its attainability are proved here. -/
theorem unit_range (a b k : ℝ) (ha : 0 ≤ a) (ab : a < b) (hb : b ≤ 1) (nk : 0 ≤ k) :
    (∃ F G : ℝ → ℝ, (∀ q ∈ Set.Icc (0 : ℝ) 1, F q ∈ Set.Icc 0 1 ∧ G q ∈ Set.Icc 0 1) ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc (0 : ℝ) 1,
        reward a b F G p p - reward a b F G p q = k * (p - q) ^ 2) ↔
      k * (a + b) ≤ b - a ∧ k * (2 - a - b) ≤ b - a := by
  let D := b - a; have pos : 0 < D := sub_pos.mpr ab
  constructor
  · rintro ⟨F, G, box, ok⟩; have u := (form a b k ab F G).1 ok 1 (by simp)
    have z := box 0 (by simp); have o := box 1 (by simp)
    obtain ⟨f, g⟩ := u; field_simp [sub_ne_zero.mpr ab.ne'] at f g
    constructor <;> nlinarith [mul_nonneg pos.le o.1.1, mul_nonneg pos.le (sub_nonneg.mpr z.1.2),
      mul_nonneg pos.le z.2.1, mul_nonneg pos.le (sub_nonneg.mpr o.2.2)]
  · rintro ⟨cf, cg⟩; let F := fun q : ℝ => k * ((a + b) / D - 2 * a * q / D - q ^ 2)
    let G := fun q : ℝ => k * (2 * (1 - a) * q / D - q ^ 2)
    refine ⟨F, G, ?_, (form a b k ab F G).2 ?_⟩
    · intro q hq
      have fscale : F q * D=k * (1 - q) * (2 * a + D * (1 + q)) := by
        dsimp [F]; field_simp; dsimp [D]; ring
      have gscale : G q * D=k * q * (2 * (1 - b) + D * (2 - q)) := by
        dsimp [G]; field_simp; dsimp [D]; ring
      have frem : k * (a + b) - F q * D = k * q * (2 * a + D * q) := by rw [fscale]; dsimp [D]; ring
      have grem : k * (2 - a - b) - G q * D = k * (1 - q) * (2 * (1 - b) + D * (1 - q)) := by
        rw [gscale]; dsimp [D]; ring
      have z := hq.1; have u := sub_nonneg.mpr hq.2; have v := sub_nonneg.mpr hb
      have F0 : 0 ≤ F q * D := by rw [fscale]; positivity
      have G0 : 0 ≤ G q * D := by rw [gscale]; positivity [show 0 ≤ 2 - q by linarith]
      have F1 : F q * D ≤ D := by
        change _ ≤ D at cf
        linarith [mul_nonneg (mul_nonneg nk z) (by positivity : 0 ≤ 2 * a + D * q)]
      have G1 : G q * D ≤ D := by
        change _ ≤ D at cg
        linarith [mul_nonneg (mul_nonneg nk u) (by positivity : 0 ≤ 2 * (1 - b) + D * (1 - q))]
      constructor <;> constructor
      · exact nonneg_of_mul_nonneg_left F0 pos
      · exact (mul_le_mul_iff_left₀ pos).mp (by simpa using F1)
      · exact nonneg_of_mul_nonneg_left G0 pos
      · exact (mul_le_mul_iff_left₀ pos).mp (by simpa using G1)
    · intro q _; dsimp [F, G, D]; constructor <;> ring

end MathlibExt.GameTheory.NoisyScoreRange
