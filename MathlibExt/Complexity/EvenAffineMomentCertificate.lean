/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Real Filter MeasureTheory
open scoped Topology

private lemma evenSum (d : ℕ) (g : ℕ → ℝ) (odd : ∀ j < d, g (2 * j + 1) = 0) :
    (∑ j∈range (2*d+1),g j)=∑ j∈range (d+1),g (2*j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    conv_lhs => rw [show 2*(d+1)+1=(2*d+1)+1+1 by omega,sum_range_succ,sum_range_succ,
        odd d (by omega),add_zero,ih (fun j h => odd j (by omega))]
    conv_rhs => rw [sum_range_succ]
    rw [show 2*d+1+1=2*(d+1) by ring]

-- The criterion for an abstract moment sequence `M`, given the binomial expansion `hF` of the
-- affine test `F a b`; the theorem below instantiates it with the moments of a random variable.
private lemma core (d : ℕ) (hd : 0 < d) (M : ℕ → ℝ) (m0 : M 0 = 1) (pos : ∀ j, 0 ≤ M (2 * j))
    (m2 : M 2 = 1) (odd : ∀ j < d, M (2 * j + 1) = 0)
    (even : ∀ j ≤ d,
      ((2 * d).choose (2 * j) : ℝ) * M (2 * j) ≤ (d.choose j : ℝ) * (2 * d - 1 : ℝ) ^ j)
    (r : ℝ) (F : ℝ → ℝ → ℝ)
    (hF : ∀ a b, F a b =
      ∑ j ∈ range (2 * d + 1), ((2 * d).choose j : ℝ) * M j * (r * b) ^ j * a ^ (2 * d - j)) :
    (∀ a b : ℝ, F a b ≤ (a ^ 2 + b ^ 2) ^ d) ↔ (2 * d - 1 : ℝ) * r ^ 2 ≤ 1 := by
  have dpos : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have done : 1≤(d:ℝ) := by exact_mod_cast hd
  let c j := ((2*d).choose (2*j):ℝ)*M (2*j)*r^(2*j)
  have cn j : 0≤c j := by dsimp only [c]; rw [pow_mul]; positivity [pos j]
  have ex a b : F a b=
      ∑ j∈range (d+1),c j*(b^2)^j*(a^2)^(d-j) := by
    rw [hF, evenSum d _ (by intro j hj; simp [odd j hj])]
    apply sum_congr rfl; intro j hj; have le := Nat.le_of_lt_succ (mem_range.mp hj)
    dsimp only [c]; rw [show 2*d-2*j=2*(d-j) by omega]; simp only [pow_mul,mul_pow]; ring
  have c0 : c 0=1 := by simp [c,m0]
  have c1 : c 1=(d:ℝ)*(2*d-1)*r^2 := by
    dsimp only [c]; norm_num [m2,Nat.cast_choose_two]; ring_nf; simp
  constructor
  · intro H
    have lower {t : ℝ} (ht : 0<t) : c 1≤((1+t)^d-1)/t := by
      have h := H 1 (sqrt t); rw [ex,sq_sqrt ht.le] at h
      simp only [one_pow,mul_one] at h
      have sub : ({0,1} : Finset ℕ)⊆range (d+1) := by
        intro j hj; simp only [mem_insert,mem_singleton] at hj
        rcases hj with rfl|rfl <;> simp; omega
      have m := sum_le_sum_of_subset_of_nonneg sub (f := fun j => c j*t^j)
        (fun j _ _ => mul_nonneg (cn j) (pow_nonneg ht.le _))
      simp [c0] at m; apply (le_div_iff₀ ht).mpr; linarith only [m,h]
    have deriv : HasDerivAt (fun t : ℝ => (1+t)^d) (d:ℝ) 0 := by
      have h0 := (hasDerivAt_pow d (1+(0:ℝ))).comp 0 ((hasDerivAt_id (0:ℝ)).const_add 1)
      convert h0 using 1 <;> first | rfl | norm_num
    have der := deriv.tendsto_slope_zero_right
    have lim : Tendsto (fun t : ℝ => ((1+t)^d-1)/t) (𝓝[>] 0) (𝓝 (d:ℝ)) := by
      simpa [div_eq_mul_inv,mul_comm] using der
    have h : c 1≤(d:ℝ) := by
      apply ge_of_tendsto lim; filter_upwards [self_mem_nhdsWithin] with t ht using lower ht
    rw [c1] at h; apply (mul_le_mul_iff_right₀ dpos).mp; nlinarith only [h]
  · intro hr a b; rw [ex,add_comm (a^2),add_pow]; apply sum_le_sum; intro j hj
    have hc := mul_le_mul_of_nonneg_right (even j (by simpa using mem_range.mp hj))
      (pow_nonneg (sq_nonneg r) j)
    have z : c j≤d.choose j := by
      dsimp only [c]; rw [pow_mul]; apply hc.trans; rw [mul_assoc, ← mul_pow]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (pow_le_one₀ (mul_nonneg (by linarith) (sq_nonneg r)) hr (n := j))
        (Nat.cast_nonneg (d.choose j) : 0≤(d.choose j:ℝ))
    have bound := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right z (pow_nonneg (sq_nonneg b) j)) (pow_nonneg (sq_nonneg a) (d-j))
    convert bound using 1; ring

/-- **Even moment bounds certify the sharp affine contraction rate.**
Let $X$ be a real random variable on a probability space with
$\mathbb E[|X|^{2d}]<\infty$ for an integer $d\ge1$, and with $\mathbb E[X^2]=1$. Suppose all
odd moments of $X$ through order $2d-1$ vanish and each even moment satisfies
$\binom{2d}{2j}\mathbb E[X^{2j}]\le\binom dj(2d-1)^j$ for $0\le j\le d$.
Then $\mathbb E[(a+rbX)^{2d}]\le(a^2+b^2)^d$ for every real $a,b$ exactly when
$(2d-1)r^2\le1$. The formulation permits either sign of the real multiplier $r$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.36(b), p. 277, which asks for the affine contraction
threshold under odd- and even-moment hypotheses. Its chapter notes attribute the exercise to
M. Kauers, R. O'Donnell, L.-Y. Tan and Y. Zhou, *Hypercontractive inequalities via SOS, and
the Frankl–Rödl graph*, arXiv 1212.5324, Section 3 (not read; unverified), which proves the
sufficiency direction (Theorem 3.2) for $0\le r\le1/\sqrt{2d-1}$ under the same moment
conditions. The statement also allows a negative multiplier $r$, and writes each even-moment
bound multiplied by $\binom{2d}{2j}$. Independent relaxability of the hypotheses is not
claimed. -/
theorem even_affine_moment_certificate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (d : ℕ) (hd : 0 < d) (hX : MemLp X (2 * d : ℕ) μ)
    (m2 : ∫ ω, X ω ^ 2 ∂μ = 1) (odd : ∀ j < d, ∫ ω, X ω ^ (2 * j + 1) ∂μ = 0)
    (even : ∀ j ≤ d, ((2 * d).choose (2 * j) : ℝ) * ∫ ω, X ω ^ (2 * j) ∂μ ≤
      (d.choose j : ℝ) * (2 * d - 1 : ℝ) ^ j) (r : ℝ) :
    (∀ a b : ℝ, ∫ ω, (a + r * b * X ω) ^ (2 * d) ∂μ ≤ (a ^ 2 + b ^ 2) ^ d) ↔
      (2 * d - 1 : ℝ) * r ^ 2 ≤ 1 := by
  have hint (j : ℕ) (hj : j ≤ 2*d) : Integrable (fun ω => X ω ^ j) μ := by
    have hj' : MemLp X (j : ℕ) μ := hX.mono_exponent (by exact_mod_cast hj)
    refine hj'.integrable_norm_pow'.mono (hX.aestronglyMeasurable.pow j)
      (Eventually.of_forall fun ω => ?_)
    simp [norm_pow]
  refine core d hd (fun j => ∫ ω, X ω ^ j ∂μ) (by simp) (fun j => integral_nonneg fun ω => ?_)
    m2 odd even r (fun a b => ∫ ω, (a + r*b*X ω)^(2*d) ∂μ) (fun a b => ?_)
  · simp only [pow_mul]; positivity
  have h ω : (a + r*b*X ω)^(2*d) =
      ∑ j∈range (2*d+1), ((2*d).choose j * (r*b)^j * a^(2*d-j)) * X ω ^ j := by
    rw [add_comm, add_pow]; exact sum_congr rfl fun j _ => by ring
  simp_rw [h]
  rw [integral_finsetSum _
    fun j hj => (hint j (Nat.le_of_lt_succ (mem_range.mp hj))).const_mul _]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]; ring

end MathlibExt.Complexity
