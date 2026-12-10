/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Sequential masses on binary strings determined by their counts
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics

/-- **Sequential count mass.** A function $q : \mathbb N \times \mathbb N \to \mathbb R$ with
$q(0, 0) = 1$, and $q(s, f) > 0$ and $q(s + 1, f) + q(s, f + 1) = q(s, f)$ for all
$s, f \in \mathbb N$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
[COLT 2016](https://proceedings.mlr.press/v49/garivier16a.pdf), §4, proof of Theorem 10 and Lemma 11
(the Krichevsky–Trofimov law); this general count-mass condition is not stated there. -/
structure IsSequentialCountMass (q : ℕ → ℕ → ℝ) : Prop where
  zero_zero : q 0 0 = 1
  pos : ∀ s f, 0 < q s f
  succ_add : ∀ s f, q (s + 1) f + q s (f + 1) = q s f

variable {q : ℕ → ℕ → ℝ}

theorem IsSequentialCountMass.le_one (hq : IsSequentialCountMass q) (s f : ℕ) : q s f ≤ 1 := by
  have hS : ∀ s f, q (s + 1) f ≤ q s f := fun s f => by
    have := hq.succ_add s f
    have := hq.pos s (f + 1)
    linarith
  have hF : ∀ s f, q s (f + 1) ≤ q s f := fun s f => by
    have := hq.succ_add s f
    have := hq.pos (s + 1) f
    linarith
  have h1 : ∀ s, q s f ≤ q 0 f := by
    intro s
    induction s with
    | zero => exact le_rfl
    | succ s ih => exact (hS s f).trans ih
  have h2 : ∀ f, q 0 f ≤ q 0 0 := by
    intro f
    induction f with
    | zero => exact le_rfl
    | succ f ih => exact (hF 0 f).trans ih
  exact (h1 s).trans ((h2 f).trans hq.zero_zero.le)

/-- **Bernoulli count-mass ratio.** For real $x$, nonnegative integer counts $s,f$ and a real
function $q$ on count pairs, the ratio is $q(s,f)/(x^s(1-x)^f)$, with division by zero
interpreted as zero. When $0\le x\le1$, the denominator is the Bernoulli likelihood of the
individual binary sequence, not the probability of the unordered count pair.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
[COLT 2016](https://proceedings.mlr.press/v49/garivier16a.pdf), Appendix C.1, proof of Theorem 10
(the two-arm mixture likelihood); this definition allows an arbitrary count function. -/
noncomputable def countMassRatio (q : ℕ → ℕ → ℝ) (x : ℝ) (s f : ℕ) : ℝ :=
  q s f / (x ^ s * (1 - x) ^ f)

theorem countMassRatio_nonneg (hq : IsSequentialCountMass q) {x : ℝ} (hx : x ∈ Set.Icc 0 1)
    (s f : ℕ) : 0 ≤ countMassRatio q x s f :=
  div_nonneg (hq.pos s f).le
    (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (by linarith [hx.2]) _))

/-- **One step of the mass ratio.** For a sequential count mass $q$, $x \in (0, 1)$ and
$s, f \in \mathbb N$, with $r(s, f) = q(s, f) / (x^s (1 - x)^f)$:
$x\,r(s + 1, f) + (1 - x)\,r(s, f + 1) = r(s, f)$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
[COLT 2016](https://proceedings.mlr.press/v49/garivier16a.pdf),
Appendix C.1 (the integrated likelihood);
the source does not state this identity for a general count mass. -/
theorem countMassRatio_step (hq : IsSequentialCountMass q) {x : ℝ} (hx : x ∈ Set.Ioo 0 1)
    (s f : ℕ) :
    x * countMassRatio q x (s + 1) f + (1 - x) * countMassRatio q x s (f + 1) =
      countMassRatio q x s f := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
  have h1 : x * (q (s + 1) f / (x ^ (s + 1) * (1 - x) ^ f)) =
      q (s + 1) f / (x ^ s * (1 - x) ^ f) := by
    rw [pow_succ]
    field_simp
  have h2 : (1 - x) * (q s (f + 1) / (x ^ s * (1 - x) ^ (f + 1))) =
      q s (f + 1) / (x ^ s * (1 - x) ^ f) := by
    rw [pow_succ]
    field_simp
  rw [countMassRatio, countMassRatio, countMassRatio, h1, h2, ← add_div, hq.succ_add]

theorem countMassRatio_le (hq : IsSequentialCountMass q) {x : ℝ} (hx : x ∈ Set.Ioo 0 1)
    {s f n : ℕ} (hs : s ≤ n) (hf : f ≤ n) :
    countMassRatio q x s f ≤ x⁻¹ ^ n * (1 - x)⁻¹ ^ n := by
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hd : 0 < x ^ s * (1 - x) ^ f := mul_pos (pow_pos hx0 s) (pow_pos hx1 f)
  calc countMassRatio q x s f ≤ 1 / (x ^ s * (1 - x) ^ f) :=
        div_le_div_of_nonneg_right (hq.le_one s f) hd.le
    _ = x⁻¹ ^ s * (1 - x)⁻¹ ^ f := by rw [one_div, mul_inv, ← inv_pow, ← inv_pow]
    _ ≤ x⁻¹ ^ n * (1 - x)⁻¹ ^ n :=
        mul_le_mul (pow_le_pow_right₀ ((one_le_inv₀ hx0).2 hx.2.le) hs)
          (pow_le_pow_right₀ ((one_le_inv₀ hx1).2 (by linarith)) hf)
          (pow_nonneg (inv_nonneg.2 hx1.le) _) (pow_nonneg (inv_nonneg.2 hx0.le) _)

end MathlibExt.Probability.Statistics
