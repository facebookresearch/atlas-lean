/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Finite propagation speed and domain of dependence for the wave equation
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.WaveFiniteSpeedWanted

open Set Metric MeasureTheory
open scoped Laplacian

/-- For a real scalar field $u$ on $\mathbb R^n\times\mathbb R$, the local wave energy at $t$ is
$\tfrac12\int_{B(x_0,c(t_0-t))}(u_t(x,t)^2+c^2\lVert\nabla_x u(x,t)\rVert^2)\,dx$. Here $u_t$ is the
time derivative taken within $[0,\infty)$, in particular the right derivative at zero. -/
noncomputable def waveEnergy {n : ℕ} (c : ℝ)
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in ball x₀ (c * (t₀ - t)),
    (derivWithin (fun s => u (x, s)) (Ici 0) t) ^ 2 +
      c ^ 2 * ‖gradient (fun y => u (y, t)) x‖ ^ 2

/-- **Finite propagation speed and domain of dependence.** For a real `C²` solution of
`u_tt - c² Δu = 0` on nonnegative times, with positive dimension, positive speed and
apex time `t₀ > 0`, the energy on each shrinking ball has a nonpositive derivative for
`0 < t < t₀` and is bounded by its initial value for `0 ≤ t < t₀`. Zero initial
displacement and velocity on `ball x₀ (c * t₀)` imply that the solution vanishes on the
entire closed backward characteristic cone, including its boundary and apex.

Initial velocity uses the right derivative `derivWithin` on `Ici 0`, consistent
with `C²` regularity on the closed time half-space. At positive times it agrees
with the ordinary derivative. Applying the cone conclusion to the difference of
two solutions shows that initial data in `closedBall x₀ (c * t₀)` determine the
solution at `(x₀, t₀)`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010,
§2.4.3, Theorem 6, pp. 83–84, and §7.2.4, Theorem 6, p. 414,
https://doi.org/10.1090/gsm/019. -/
theorem_wanted finite_speed_domain_of_dependence
    (n : ℕ) (hn : 1 ≤ n) (c : ℝ) (hc : 0 < c)
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0))
    (hwave : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, 0 < t →
      iteratedDeriv 2 (fun s => u (x, s)) t = c ^ 2 * (Δ (fun y => u (y, t))) x)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    (∀ t ∈ Ioo 0 t₀, ∃ e' : ℝ,
      HasDerivAt (waveEnergy c u x₀ t₀) e' t ∧ e' ≤ 0) ∧
    (∀ t ∈ Ico 0 t₀, waveEnergy c u x₀ t₀ t ≤ waveEnergy c u x₀ t₀ 0) ∧
    ((∀ x ∈ ball x₀ (c * t₀), u (x, 0) = 0 ∧
      derivWithin (fun s => u (x, s)) (Ici 0) 0 = 0) →
      ∀ t ∈ Icc 0 t₀, ∀ x ∈ closedBall x₀ (c * (t₀ - t)), u (x, t) = 0)

end MathlibExt.Analysis.PDE.WaveFiniteSpeedWanted
