/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.FiellerRatioIntervals

/-!
# Tests for Fieller's interval and the delta-method variance of a ratio estimate

* Each shape of Fieller's set at $z = 1$: the interval $[0, 1]$ for $a = 1$, $b = 2$,
  $v_{aa} = 1$, $v_{ab} = v_{bb} = 0$ ($A = 4 > 0$); the complement of $(-1, 1)$ for $a = 1$,
  $b = 0$, $v_{aa} = v_{ab} = 0$, $v_{bb} = 1$ ($A = -1$, $B^2 - AD = 1$); the whole line for
  $a = b = 0$, $v_{aa} = v_{bb} = 1$, $v_{ab} = 0$ ($A = -1$, $B^2 - AD = -1$); the half-line
  $[1/2, \infty)$ for $a = b = 1$, $v_{aa} = v_{ab} = 0$, $v_{bb} = 1$ ($A = 0$, $B = 1$); and the
  empty set for $a = 1$, $b = v_{aa} = v_{ab} = v_{bb} = 0$ ($A = B = 0$, $D = 1$).
* At $\alpha = 1/20$, Fieller's set contains the ratio of the means with probability $19/20$.
* For independent $Y$ and $X$ of variance $1$, the first-order expansion of $Y / X$ at $(1, 1)$ has
  variance $2$.
-/

open MeasureTheory ProbabilityTheory
open WantedExt.Probability.Statistics.FiellerRatioWanted (fiellerSet)

namespace MathlibExtTest.Probability.Statistics.FiellerRatioIntervals

-- `A > 0`: a bounded closed interval.
example : fiellerSet 1 2 1 0 0 1 = Set.Icc 0 1 := by
  have h := ((fiellerSet_explicit_shape 1 2 1 0 0 1 4 2 0 zero_le_one le_rfl (by norm_num)
    one_pos (by norm_num) (by norm_num) (by norm_num)).2.2.1 (by norm_num)).2.2
  have hs : √((2 : ℝ) ^ 2 - 4 * 0) = 2 := by
    rw [show (2 : ℝ) ^ 2 - 4 * 0 = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq zero_le_two
  rw [h, hs]
  norm_num

-- `A < 0` and `B² - A D > 0`: the complement of a bounded open interval.
example : fiellerSet 1 0 0 0 1 1 = (Set.Ioo (-1) 1)ᶜ := by
  have h := (((fiellerSet_explicit_shape 1 0 0 0 1 1 (-1) 0 1 le_rfl zero_le_one (by norm_num)
    one_pos (by norm_num) (by norm_num) (by norm_num)).2.2.2.1 (by norm_num)).1
    (by norm_num)).2
  have hs : √((0 : ℝ) ^ 2 - -1 * 1) = 1 := by norm_num
  rw [h, hs]
  norm_num

-- `A < 0` and `B² - A D ≤ 0`: the whole line.
example : fiellerSet 0 0 1 0 1 1 = Set.univ :=
  (((fiellerSet_explicit_shape 0 0 1 0 1 1 (-1) 0 (-1) zero_le_one zero_le_one (by norm_num)
    one_pos (by norm_num) (by norm_num) (by norm_num)).2.2.2.1 (by norm_num)).2 (by norm_num))

-- `A = 0` and `B > 0`: a half-line.
example : fiellerSet 1 1 0 0 1 1 = Set.Ici (1 / 2) := by
  have h := (((fiellerSet_explicit_shape 1 1 0 0 1 1 0 1 1 le_rfl zero_le_one (by norm_num)
    one_pos (by norm_num) (by norm_num) (by norm_num)).2.2.2.2 rfl).1 one_pos)
  rw [h]
  norm_num

-- `A = 0`, `B = 0` and `D > 0`: the empty set, with `b = 0` and `v_bb = 0`.
example : fiellerSet 1 0 0 0 0 1 = ∅ :=
  ((((fiellerSet_explicit_shape 1 0 0 0 0 1 0 0 1 le_rfl le_rfl (by norm_num) one_pos
    (by norm_num) (by norm_num) (by norm_num)).2.2.2.2 rfl).2.2 rfl).2 one_pos).1

-- The level `19/20` at `α = 1/20`.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (a b : Ω → ℝ)
    (hG : HasGaussianLaw (fun ω => (a ω, b ω)) μ) (vaa vab vbb θ : ℝ)
    (hvaa : Var[a; μ] = vaa) (hvbb : Var[b; μ] = vbb) (hvab : cov[a, b; μ] = vab)
    (hb : ∫ ω, b ω ∂μ ≠ 0) (hθ : θ = (∫ ω, a ω ∂μ) / ∫ ω, b ω ∂μ)
    (hV : 0 < vaa - 2 * θ * vab + θ ^ 2 * vbb) :
    μ.real {ω | θ ∈ fiellerSet (a ω) (b ω) vaa vab vbb
      (cdfQuantile (gaussianReal 0 1) (1 - 1 / 20 / 2))} = 19 / 20 := by
  rw [(measureReal_mem_fiellerSet_cdfQuantile μ a b hG vaa vab vbb θ (1 / 20) hvaa hvbb hvab hb
    hθ hV (by norm_num)).2.2]
  norm_num

-- Independent `Y` and `X` of variance `1`, expanded at `(1, 1)`.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (Y X : Ω → ℝ)
    (hY : MemLp Y 2 μ) (hX : MemLp X 2 μ) (hYv : Var[Y; μ] = 1) (hXv : Var[X; μ] = 1)
    (hind : IndepFun Y X μ) :
    Var[fun ω => 1 / 1 + fderiv ℝ (fun p : ℝ × ℝ => p.1 / p.2) (1, 1) ((Y ω, X ω) - (1, 1)); μ] =
      2 := by
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => p.1 / p.2) (1, 1) := by
    fun_prop (disch := norm_num)
  rw [(variance_firstOrderExpansion_div μ Y X hY hX 1 1 one_ne_zero _ hd.hasFDerivAt).2 hind,
    hYv, hXv]
  norm_num

end MathlibExtTest.Probability.Statistics.FiellerRatioIntervals
