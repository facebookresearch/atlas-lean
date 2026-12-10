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

A sequential count mass assigns to each pair $(s, f)$ of counts the mass of one binary sequence
with $s$ ones and $f$ zeros, consistently in the length of the sequence. Dividing it by the
Bernoulli likelihood $x^s (1 - x)^f$ gives a likelihood ratio whose one-step average under the
Bernoulli law of mean $x$ is unchanged.

## Main statements

* `MathlibExt.Probability.Statistics.IsSequentialCountMass`: the three defining conditions.
* `MathlibExt.Probability.Statistics.countMassRatio_step`: the one-step identity of the ratio.
* `MathlibExt.Probability.Statistics.countMassRatio_le`: a bound on the ratio after $n$ steps.

## References

* A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th Annual
  Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research 49 (2016),
  pp. 998–1027, <https://proceedings.mlr.press/v49/garivier16a.pdf>, §4, Lemma 11 (PDF pp. 10–11
  of 30) and Appendix C.1 (PDF pp. 25–26 of 30).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics

/-- **Sequential count mass.** A function $q : \mathbb N \times \mathbb N \to \mathbb R$ with
$q(0, 0) = 1$, and $q(s, f) > 0$ and $q(s + 1, f) + q(s, f + 1) = q(s, f)$ for all
$s, f \in \mathbb N$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §4,
Lemma 11 (PDF pp. 10–11 of 30) (the Krichevsky–Trofimov distribution, a probability law on
$\{0, 1\}^n$, used in the proof sketch of Theorem 10, PDF pp. 10–11 of 30); the source does not
state this condition for a general function of the counts. -/
structure IsSequentialCountMass (q : ℕ → ℕ → ℝ) : Prop where
  /-- The empty count pair has mass $1$: $q(0, 0) = 1$. -/
  zero_zero : q 0 0 = 1
  /-- Every count pair has positive mass: $q(s, f) > 0$. -/
  pos : ∀ s f, 0 < q s f
  /-- The masses of the two extensions add up: $q(s + 1, f) + q(s, f + 1) = q(s, f)$. -/
  succ_add : ∀ s f, q (s + 1) f + q s (f + 1) = q s f

variable {q : ℕ → ℕ → ℝ}

/-- **A sequential count mass is at most one.** If $q$ is a sequential count mass, then
$q(s, f) \le 1$ for all $s, f \in \mathbb N$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §4,
Lemma 11 (PDF pp. 10–11 of 30) (the Krichevsky–Trofimov distribution is a probability law on
$\{0, 1\}^n$); the source does not state this bound for a general count mass. -/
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
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Appendix
C.1 (PDF p. 26 of 30) (compares, in the proof of Theorem 10, the Krichevsky–Trofimov probabilities
of two arms' observations with their Bernoulli likelihoods); the source does not state this ratio
for an arbitrary function of the counts. -/
noncomputable def countMassRatio (q : ℕ → ℕ → ℝ) (x : ℝ) (s f : ℕ) : ℝ :=
  q s f / (x ^ s * (1 - x) ^ f)

/-- **The count-mass ratio is nonnegative.** If $q$ is a sequential count mass and
$0 \le x \le 1$, then $q(s, f) / (x^s (1 - x)^f) \ge 0$ for all $s, f \in \mathbb N$, with
division by zero read as zero.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Appendix
C.1 (PDF pp. 25–26 of 30) (ratios of likelihoods of the observations); the source does not state
this inequality. -/
theorem countMassRatio_nonneg (hq : IsSequentialCountMass q) {x : ℝ} (hx : x ∈ Set.Icc 0 1)
    (s f : ℕ) : 0 ≤ countMassRatio q x s f :=
  div_nonneg (hq.pos s f).le
    (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (by linarith [hx.2]) _))

/-- **One step of the mass ratio.** For a sequential count mass $q$, $x \in (0, 1)$ and
$s, f \in \mathbb N$, with $r(s, f) = q(s, f) / (x^s (1 - x)^f)$:
$x\,r(s + 1, f) + (1 - x)\,r(s, f + 1) = r(s, f)$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Appendix
C.1 (PDF pp. 25–26 of 30) (the partially integrated likelihood, a probability distribution); the
source does not state this identity for a general count mass. -/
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

/-- **Bound on the count-mass ratio.** If $q$ is a sequential count mass, $0 < x < 1$ and
$s, f, n \in \mathbb N$ satisfy $s \le n$ and $f \le n$, then
$q(s, f) / (x^s (1 - x)^f) \le x^{-n} (1 - x)^{-n}$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Appendix
C.1 (PDF pp. 25–26 of 30) (ratios of likelihoods of the observations); the source does not state
this bound. -/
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
