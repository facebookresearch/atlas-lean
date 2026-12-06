/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Convex.AcceleratedGradient
public import MathlibExt.Analysis.Convex.GradientDescent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace WantedExt.Analysis.NesterovWanted

/-- **Nesterov's accelerated gradient rate for smooth convex functions.** On Euclidean
`ℝⁿ`, let `f` be convex and differentiable with `β`-Lipschitz gradient, where `β > 0`, and
let `u` be a global minimizer. Set `l 0 = 0`,
`l (k + 1) = (1 + √(1 + 4 * l k ^ 2)) / 2`, and `γ k = (1 - l k) / l (k + 1)`.
Starting from arbitrary `x 1 = y 1`, for each `k ≥ 1` take the gradient step
`y (k + 1) = x k - (1 / β) • gradient f (x k)` and the momentum step
`x (k + 1) = (1 - γ k) • y (k + 1) + γ k • y k`.
Then `f (y t) - f u ≤ 2 * β * ‖x 1 - u‖ ^ 2 / (t : ℝ) ^ 2` for every `t ≥ 1`,
including the initial point. The domain `EuclideanSpace ℝ (Fin n)` carries the Euclidean norm.

Source: Sébastien Bubeck, *Convex Optimization: Algorithms and Complexity*, Foundations and
Trends in Machine Learning 8(3–4):231–357 (2015), §3.7.2, Theorem 3.19, arXiv:1405.4980. -/
theorem_wanted nesterov_accelerated_gradient_rate {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ} (hβ : 0 < β)
    (hconvex : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f)
    (hsmooth : LipschitzWith ⟨β, hβ.le⟩ (gradient f))
    (u : EuclideanSpace ℝ (Fin n)) (hmin : IsMinOn f Set.univ u)
    {l γ : ℕ → ℝ} (hl₀ : l 0 = 0)
    (hl : ∀ k : ℕ, l (k + 1) = (1 + Real.sqrt (1 + 4 * l k ^ 2)) / 2)
    (hγ : ∀ k : ℕ, γ k = (1 - l k) / l (k + 1))
    {x y : ℕ → EuclideanSpace ℝ (Fin n)} (hinit : x 1 = y 1)
    (hy : ∀ k : ℕ, 1 ≤ k → y (k + 1) = x k - (1 / β) • gradient f (x k))
    (hx : ∀ k : ℕ, 1 ≤ k →
      x (k + 1) = (1 - γ k) • y (k + 1) + γ k • y k)
    {t : ℕ} (ht : 1 ≤ t) :
    f (y t) - f u ≤ 2 * β * ‖x 1 - u‖ ^ 2 / (t : ℝ) ^ 2

end WantedExt.Analysis.NesterovWanted
