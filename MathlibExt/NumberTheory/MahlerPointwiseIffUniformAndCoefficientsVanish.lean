/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Tactic

/-!
# Pointwise convergence detects a Mahler series

At the single point $-1$ the binomial coefficients alternate between the two signs. Thus
an ordered series converging at every point has coefficients tending to zero. Mathlib’s
binomial basis functions have norm at most one everywhere, so the ultrametric summability
criterion in the space of continuous maps gives the uniform limit.
-/

namespace MathlibExt.NumberTheory
open Finset Filter Topology PadicInt

/-- **Pointwise convergence, uniform convergence and decay are equivalent for a Mahler series.**
For a prime $p$ and an arbitrary sequence $a_k\in\mathbb C_p$, consider the partial sums
$S_N(x)=\sum_{k<N}\binom{x}{k}a_k$ on $\mathbb Z_p$. They converge at every point if and only
if they converge uniformly (in the uniform norm on continuous maps on the compact $p$-adic
integers), if and only if $a_k\to0$. In that case the pointwise sum
$x\mapsto\sum_k\binom{x}{k}a_k$ is continuous.

Source: Pete L. Clark, *Algebraic Number Theory II: Valuations, Local Fields and Adeles*,
Lemma 4.3(a,b), p. 129 (not read; unverified). -/
public theorem mahler_pointwise_iff_uniform_and_coefficients_vanish (p : ℕ) [Fact p.Prime]
    (a : ℕ → ℂ_[p]) :
    let sums (N : ℕ) := ∑ k ∈ range N, (⟨fun x ↦ ((mahler k x : ℚ_[p]) : ℂ_[p]) * a k,
      by fun_prop⟩ : C(ℤ_[p], ℂ_[p]))
    let pointwise := ∀ x : ℤ_[p], ∃ y : ℂ_[p], Tendsto (fun N ↦ sums N x) atTop (𝓝 y)
    let uniform := ∃ f : C(ℤ_[p], ℂ_[p]), Tendsto sums atTop (𝓝 f)
    (pointwise ↔ Tendsto a atTop (𝓝 0)) ∧ (uniform ↔ pointwise) ∧
      (pointwise → Continuous (fun x : ℤ_[p] ↦ ∑' k, ((mahler k x : ℚ_[p]) : ℂ_[p]) * a k)) := by
  intro sums pointwise uniform
  let T (k : ℕ) : C(ℤ_[p], ℂ_[p]) := ⟨fun x ↦ ((mahler k x : ℚ_[p]) : ℂ_[p]) * a k,by fun_prop⟩
  have eval (hu : uniform) : pointwise := by
    obtain ⟨f,hf⟩ := hu; intro x; refine ⟨f x,?_⟩
    exact ((show Continuous (fun g : C(ℤ_[p], ℂ_[p]) ↦ g x) by fun_prop).tendsto f).comp hf
  have decay (hp : pointwise) : Tendsto a atTop (𝓝 0) := by
    obtain ⟨z,hz⟩ := hp (-1)
    have diff : Tendsto (fun n : ℕ ↦ sums (n+1) (-1) - sums n (-1)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,sub_self] using (hz.comp (tendsto_add_atTop_nat 1)).sub hz
    have h : Tendsto (fun n ↦ T n (-1)) atTop (𝓝 0) := by
      apply diff.congr; intro n; change (∑ k ∈ range (n+1), T k) (-1)-(∑ k ∈ range n, T k) (-1)=_
      simp [sum_range_succ]
    rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
    apply h.congr; intro n
    change ‖((mahler n (-1 : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) * a n‖ = _
    rw [norm_mul,PadicComplex.norm_extends',norm_coe,mahler_apply,
      Ring.choose_neg',Ring.multichoose_one]
    rcases Int.units_eq_one_or (n : ℤ).negOnePow with hs|hs <;> simp [hs]
  have series (ha : Tendsto a atTop (𝓝 0)) : Summable T := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop,tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ ↦ norm_nonneg _) _ (tendsto_zero_iff_norm_tendsto_zero.mp ha)
    intro k; rw [ContinuousMap.norm_le_of_nonempty]; intro x
    change ‖((mahler k x : ℚ_[p]) : ℂ_[p]) * a k‖ ≤ _
    rw [norm_mul,PadicComplex.norm_extends',norm_coe]
    exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)
  have conv (ha : Tendsto a atTop (𝓝 0)) : uniform := ⟨_,(series ha).hasSum.tendsto_sum_nat⟩
  refine ⟨⟨decay,fun ha ↦ eval (conv ha)⟩,⟨eval,fun h ↦ conv (decay h)⟩,?_⟩
  intro h
  exact (∑' k, T k).continuous.congr (fun x ↦ (ContinuousMap.tsum_apply (series (decay h)) x).symm)

end MathlibExt.NumberTheory
