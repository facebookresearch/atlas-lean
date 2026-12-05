/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.PlanarStability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.ThresholdBarrier
import MathlibExt.Analysis.ODE.LinearizedStability
import MathlibExt.Analysis.ODE.PlanarCompetitive
import MathlibExt.Analysis.ODE.RectangularInvariant
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Const

import Mathlib.Tactic

/-!
# An allelopathic phytoplankton model with a fear effect

Chen, Chen, Srivastava and Parshad model a toxin-producing phytoplankton species `x` competing with
a non-toxic species `y`, whose growth is reduced by fear of the toxic one (the factor
`1 / (1 + k x)`) and by its toxin (the term `m x y`). In nondimensional form (their system (6)),

  `x' = b x (1 - x - c y)`,  `y' = y (1 / (1 + k x) - y - a x - m x y)`,

with all parameters positive: `c` and `a` are interspecific competition coefficients, `k` is the
fear level and `m` the toxin release rate. Let `k* = 1 / a - 1` and
`P(x) = (1 + k x) (1 - x + a c x + m x (1 - x)) - c`; the source's cubic (20) is `u = -P`.

## Main definitions

* `field`, `jacobian`: the vector field and its Jacobian matrix (12).
* `cubic`: the cubic `P`.
* `IsSolution`: forward solutions on `[0, ∞)`.
* `IsPermanent`: permanence (Definition 2.1 of the source).
* `IsGloballyAsymptoticallyStableOn`: global asymptotic stability of a point on a set of initial
  states.
* `mSN`, `aSN`: the values `m_SN` and `a₁` of the saddle-node bifurcation.
* `IsClassicalSolution`: classical solutions of the diffusive model with Neumann conditions.

## Main results

`dynamics_stability_saddleNode` states, for `a, b, c, k, m > 0` unless said otherwise:

* forward solutions start from every state with `x, y ≥ 0`; those with `x(0), y(0) > 0` stay
  positive, below `max (x(0), 1)` and `max (y(0), 1)`, and eventually within any `ε > 0` of
  `[1 - c, 1]` and `[(1 / (1 + k) - a) / (1 + m), 1]`; for `0 < k < k*` and `0 < c < 1` the system
  is permanent;
* the equilibria with `x = 0` or `y = 0` are `(0, 0)`, `(1, 0)`, `(0, 1)`; `jacobian` is the
  derivative of `field` wherever `1 + k x ≠ 0`, and its eigenvalues and trace–determinant types at
  these points are: `b, 1` (unstable node) at `(0, 0)`; `-b, 1 / (1 + k) - a` (stable node for
  `k > k*`, saddle for `k < k*`) at `(1, 0)`; `b (1 - c), -1` (stable node for `c > 1`, saddle for
  `c < 1`) at `(0, 1)`;
* the positive equilibria are the points `(x, (1 - x) / c)` with `0 < x < 1` and `P(x) = 0`, and
  for `0 < c < 1`, `0 < k < k*` there is exactly one;
* the Dulac function `1 / (x y)` gives the field negative divergence on the open positive quadrant;
  no solution there is periodic unless constant; for `0 < c < 1`, `0 < k < k*` the positive
  equilibrium is a stable node and globally asymptotically stable on the open positive quadrant;
* for `b, c > 0`, `0 < E < 1` and `k > 0`, with `a = a₁`, `k < 1 / a₁ - 1` and
  `c ≠ (E³ k³ + 3 E² k² + 3 E k + 1) / (3 E² k² + 3 E k + 1)`, the pair `(a₁, m_SN)` is the only one
  with `P(E) = P'(E) = 0`; at `m = m_SN` the point
  `(E, (1 - E) / c)` is an equilibrium with eigenvalues `0` and a negative one, and for `m` near
  `m_SN` the positive equilibria near it are none on one side of `m_SN` and a saddle and a stable
  node on the other;
* for `k > 0`, a forward solution with `x(0) > 0`, taken constant in space, is a classical solution
  of the diffusive model with Neumann conditions on any set `Ω`.

## Implementation notes

States are vectors `z : Fin 2 → ℝ` with `z 0 = x` and `z 1 = y`, normed by the maximum norm.
Linear types are `MathlibExt.Biology.Dynamics.PlanarStability.linearType` of the trace and
determinant of the Jacobian. Positivity and the bounds use
`MathlibExt.Analysis.ODE.BarrierDissipation` and `MathlibExt.Analysis.ODE.ThresholdBarrier`;
existence uses `MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc`, and local stability
`MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt`.

The source proves the absence of limit cycles with the Bendixson–Dulac criterion and Dulac function
`1 / (x y)`, and global stability by combining it with the local stability of the positive
equilibrium. Here the field is competitive on the open positive quadrant (`∂x'/∂y ≤ 0` and
`∂y'/∂x ≤ 0`), so every forward orbit in a compact part of it converges to an equilibrium
(`MathlibExt.Analysis.ODE.PlanarCompetitive.exists_tendsto_of_competitive`); this gives both the
absence of periodic orbits and global attraction. The source checks Sotomayor's transversality
conditions for the saddle-node bifurcation; here the theorem gives the equilibrium structure on
either side of `m_SN` and the eigenvalues at `m = m_SN`.

Not stated here: the global existence, uniqueness and regularity of solutions of the diffusive
model from nonnegative bounded initial data (the source's Lemmas 5 and 6), which
`WantedExt.Biology.Dynamics.AllelopathicPhytoplanktonFearWanted` states; the nonhyperbolic
cases `k = k*` and `c = 1`, the table of positive equilibria and the transcritical and pitchfork
bifurcations of the source's Sections 3, 4 and 6; and its results for a spatially varying fear
function.

## References

* S. Chen, F. Chen, V. Srivastava and R. D. Parshad, *Dynamical analysis of an allelopathic
  phytoplankton model with fear effect*, arXiv:2309.08383 (2023), version 1, numbering as there;
  published in Qualitative Theory of Dynamical Systems 23 (2024), 189.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

open MathlibExt.Biology.Dynamics.PlanarStability

namespace Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear

/-! ### The model -/

/-- **Allelopathic phytoplankton model with fear: vector field.** For all real `a`, `b`, `c`, `k`,
`m` and `z : Fin 2 → ℝ`, with `x = z 0` and `y = z 1`,
`field a b c k m z = (b x (1 - x - c y), y (1 / (1 + k x) - y - a x - m x y))`, with `1 / 0` read
as `0`.

The source's system (6) has all parameters positive and `x, y > 0`.

Source: S. Chen, F. Chen, V. Srivastava and R. D. Parshad, arXiv:2309.08383 (2023), version 1,
system (6). -/
def field (a b c k m : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![b * z 0 * (1 - z 0 - c * z 1), z 1 * (1 / (1 + k * z 0) - z 1 - a * z 0 - m * z 0 * z 1)]

/-- **Allelopathic phytoplankton model with fear: Jacobian matrix.** For all real `a`, `b`, `c`,
`k`, `m`, `x`, `y`, `jacobian a b c k m x y` is the matrix with rows
`(b (1 - 2 x - c y), -b c x)` and
`(-y (k / (1 + k x)² + a + m y), 1 / (1 + k x) - 2 y - a x - 2 m x y)`, with quotients by `0`
read as `0`.

The source's matrix (12) is written for its system (6), whose parameters are positive.

Source: S. Chen, F. Chen, V. Srivastava and R. D. Parshad, arXiv:2309.08383 (2023), version 1,
(12). -/
def jacobian (a b c k m x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![b * (1 - 2 * x - c * y), -(b * c * x);
    -(y * (k / (1 + k * x) ^ 2 + a + m * y)), 1 / (1 + k * x) - 2 * y - a * x - 2 * m * x * y]

/-- **Allelopathic phytoplankton model with fear: the cubic `P`.** For all real `a`, `c`, `k`,
`m`, `x`, `cubic a c k m x = (1 + k x) (1 - x + a c x + m x (1 - x)) - c`.

The source's cubic (20) is `u(x) = k m x³ + ((1 - a c - m) k + m) x² + (1 - a c - k - m) x +
c - 1 = -P(x)`, for positive parameters.

Source: S. Chen, F. Chen, V. Srivastava and R. D. Parshad, arXiv:2309.08383 (2023), version 1,
(20). -/
def cubic (a c k m x : ℝ) : ℝ := (1 + k * x) * (1 - x + a * c * x + m * x * (1 - x)) - c

/-- **Allelopathic phytoplankton model with fear: forward solutions.** For all real `a`, `b`, `c`,
`k`, `m` and `γ : ℝ → Fin 2 → ℝ`, `IsSolution a b c k m γ` says that at every time `t ≥ 0` the curve
`γ` has two-sided derivative `field a b c k m (γ t)`.

The source's solutions of system (6) are defined for `t ≥ 0`, with `x(0), y(0) > 0` (7).
`MathlibExt.Analysis.ODE.BarrierDissipation.hasDerivAt_extend` continues a curve with one-sided
derivatives on `[0, ∞)` linearly to negative times, with two-sided derivatives at every `t ≥ 0`.

Source: S. Chen, F. Chen, V. Srivastava and R. D. Parshad, arXiv:2309.08383 (2023), version 1,
system (6) and (7). -/
def IsSolution (a b c k m : ℝ) (γ : ℝ → Fin 2 → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt γ (field a b c k m (γ t)) t

/-- **Allelopathic phytoplankton model with fear: global asymptotic stability on a set.** For all
real `a`, `b`, `c`, `k`, `m`, every `S ⊆ ℝ²` and `P ∈ ℝ²`, `IsGloballyAsymptoticallyStableOn
a b c k m S P` says: for every `ε > 0` there is `δ > 0` such that every forward solution with
`‖γ 0 - P‖ < δ` has `‖γ t - P‖ < ε` for all `t ≥ 0` (Lyapunov stability), and every forward
solution with `γ 0 ∈ S` converges to `P`. Here `‖·‖` is the maximum norm.

The source's Theorem 7 calls its positive equilibrium globally stable, without a definition.

Source: S. Chen, F. Chen, V. Srivastava and R. D. Parshad, arXiv:2309.08383 (2023), version 1,
Theorem 7. -/
def IsGloballyAsymptoticallyStableOn (a b c k m : ℝ) (S : Set (Fin 2 → ℝ))
    (P : Fin 2 → ℝ) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ γ, IsSolution a b c k m γ → ‖γ 0 - P‖ < δ → ∀ t, 0 ≤ t → ‖γ t - P‖ < ε) ∧
    ∀ γ, IsSolution a b c k m γ → γ 0 ∈ S → Tendsto γ atTop (𝓝 P)

/-- **Allelopathic phytoplankton model with fear: permanence.** For all real `a`, `b`, `c`, `k`,
`m`, `IsPermanent a b c k m` says that there are constants `m₀, M₀ > 0` such that every forward
solution with `x(0), y(0) > 0` satisfies, for every `ε > 0`, eventually
`m₀ - ε ≤ x(t), y(t) ≤ M₀ + ε`.

The source's Definition 2.1 asks for `m₀ ≤ lim inf ≤ lim sup ≤ M₀` for both coordinates, with
`m₀, M₀ > 0` independent of the solution.

Source: S. Chen, F. Chen, V. Srivastava and R. D. Parshad, arXiv:2309.08383 (2023), version 1,
Definition 2.1. -/
def IsPermanent (a b c k m : ℝ) : Prop :=
  ∃ m₀ M₀ : ℝ, 0 < m₀ ∧ 0 < M₀ ∧ ∀ γ, IsSolution a b c k m γ → 0 < γ 0 0 → 0 < γ 0 1 →
    ∀ ε > 0, ∀ᶠ t in atTop, ∀ i, m₀ - ε ≤ γ t i ∧ γ t i ≤ M₀ + ε

/-- **Allelopathic phytoplankton model with fear: the saddle-node value `m_SN`.** For all real `c`,
`k`, `E`,
`mSN c k E = (-E² k² + 2 E c k - 2 E k + c - 1) / (E² (E² k² + 2 E k + 1))`, with `x / 0` read as
`0`.

The source writes `m_SN` in its Section 6.3, under `m > m₁`, `c > 1` and `0 < k < k*`, for the
abscissa `E` of a positive equilibrium.

Source: S. Chen, F. Chen, V. Srivastava and R. D. Parshad, arXiv:2309.08383 (2023), version 1,
Section 6.3. -/
def mSN (c k E : ℝ) : ℝ :=
  (-E ^ 2 * k ^ 2 + 2 * E * c * k - 2 * E * k + c - 1) / (E ^ 2 * (E ^ 2 * k ^ 2 + 2 * E * k + 1))

/-- **Allelopathic phytoplankton model with fear: the saddle-node value `a₁`.** For all real `c`,
`k`, `E`, `aSN c k E` is
`(E⁴ k² - 2 E³ k² + 2 E³ k + 3 E² c k + E² k² - 4 E² k - 2 E c k + E² + 2 E c + 2 E k - 2 E - c + 1)
/ (c E² (E² k² + 2 E k + 1))`, with `x / 0` read as `0`.

The source writes `a₁` in its Section 6.3, under `m > m₁`, `c > 1` and `0 < k < k*`, for the
abscissa `E` of a positive equilibrium.

Source: S. Chen, F. Chen, V. Srivastava and R. D. Parshad, arXiv:2309.08383 (2023), version 1,
Section 6.3. -/
def aSN (c k E : ℝ) : ℝ :=
  (E ^ 4 * k ^ 2 - 2 * E ^ 3 * k ^ 2 + 2 * E ^ 3 * k + 3 * E ^ 2 * c * k + E ^ 2 * k ^ 2 -
      4 * E ^ 2 * k - 2 * E * c * k + E ^ 2 + 2 * E * c + 2 * E * k - 2 * E - c + 1) /
    (c * E ^ 2 * (E ^ 2 * k ^ 2 + 2 * E * k + 1))

/-- **Allelopathic phytoplankton model with fear: classical solutions of the diffusive model.** For
every `n`, `Ω ⊆ ℝⁿ` (`ℝⁿ = EuclideanSpace ℝ (Fin n)`), `ρ : ℝⁿ → ℝ`, all real `d₁`, `d₂`, `a`, `b`,
`c`, `k`, `m` and `u, v : ℝ → ℝⁿ → ℝ`, `IsClassicalSolution Ω ρ d₁ d₂ a b c k m u v` says that
`(u, v)` is a classical solution for times `t > 0` of

  `u_t = d₁ Δu + b u (1 - u - c v)`,  `v_t = d₂ Δv + v (1 / (1 + k u) - v - a u - m u v)` in `Ω`,

with zero derivative of `u` and `v` in the direction `∇ρ` on the boundary `∂Ω`: the maps
`(t, x) ↦ u(t, x), v(t, x)` are `C¹` on `(0, ∞) × Ω`; for each `t > 0`, `u(t, ·)` and `v(t, ·)` are
`C²` on `Ω` and `C¹` on its closure `Ω̄`; the two equations hold at every `t > 0` and `x ∈ Ω`, where
`Δ` is the Laplacian and `1 / 0` is read as `0`; and at every `t > 0` and `x ∈ ∂Ω` the derivatives
of `u(t, ·)` and `v(t, ·)` within `Ω̄` at `x`, applied to `∇ρ(x)`, are `0`.

The source's system (32) has `d₁, d₂ > 0`, positive parameters, a fear function `k(x) ≥ 0` and the
outward normal derivative on the boundary of a bounded domain `Ω`; its Lemma 6 calls a solution
classical when `(u, v) ∈ C¹(0, T; C²(Ω))` for every `T`.

Source: S. Chen, F. Chen, V. Srivastava and R. D. Parshad, arXiv:2309.08383 (2023), version 1,
Section 8, system (32) and Lemma 6. -/
def IsClassicalSolution {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (d₁ d₂ a b c k m : ℝ)
    (u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2) (Ioi 0 ×ˢ Ω) ∧
  ContDiffOn ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) => v p.1 p.2) (Ioi 0 ×ˢ Ω) ∧
  (∀ t, 0 < t → ContDiffOn ℝ 2 (u t) Ω ∧ ContDiffOn ℝ 2 (v t) Ω ∧
    ContDiffOn ℝ 1 (u t) (closure Ω) ∧ ContDiffOn ℝ 1 (v t) (closure Ω)) ∧
  (∀ t, 0 < t → ∀ x ∈ Ω,
    HasDerivAt (fun s => u s x)
      (d₁ * Laplacian.laplacian (u t) x + b * u t x * (1 - u t x - c * v t x)) t ∧
    HasDerivAt (fun s => v s x)
      (d₂ * Laplacian.laplacian (v t) x +
        v t x * (1 / (1 + k * u t x) - v t x - a * u t x - m * u t x * v t x)) t) ∧
  (∀ t, 0 < t → ∀ x ∈ frontier Ω,
    fderivWithin ℝ (u t) (closure Ω) x (gradient ρ x) = 0 ∧
    fderivWithin ℝ (v t) (closure Ω) x (gradient ρ x) = 0)

-- The two rates of the model.
private def xDot (b c x y : ℝ) : ℝ := b * x * (1 - x - c * y)

private def yDot (a k m x y : ℝ) : ℝ := y * (1 / (1 + k * x) - y - a * x - m * x * y)

section Algebra

variable {a b c k m : ℝ}

private theorem field_zero (a b c k m : ℝ) (z : Fin 2 → ℝ) :
    field a b c k m z 0 = xDot b c (z 0) (z 1) := rfl

private theorem field_one (a b c k m : ℝ) (z : Fin 2 → ℝ) :
    field a b c k m z 1 = yDot a k m (z 0) (z 1) := rfl

private theorem field_eq_zero_iff {z : Fin 2 → ℝ} :
    field a b c k m z = 0 ↔ xDot b c (z 0) (z 1) = 0 ∧ yDot a k m (z 0) (z 1) = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [field_zero] using congrFun h 0, by simpa [field_one] using congrFun h 1⟩
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · simpa [field_zero] using h0
    · simpa [field_one] using h1

-- Along the line `y = (1 - x) / c`, the bracket of `yDot` is `-P(x) / (c (1 + k x))`.
private theorem bracket_eq (hc : c ≠ 0) {x : ℝ} (hx : 1 + k * x ≠ 0) :
    1 / (1 + k * x) - (1 - x) / c - a * x - m * x * ((1 - x) / c) =
      -cubic a c k m x / (c * (1 + k * x)) := by
  unfold cubic
  field_simp
  ring

/-- The positive equilibria are the points `(x, (1 - x) / c)` with `0 < x < 1` and `P(x) = 0`. -/
private theorem pos_equilibrium_iff (hb : 0 < b) (hc : 0 < c) (hk : 0 ≤ k) (z : Fin 2 → ℝ) :
    (0 < z 0 ∧ 0 < z 1 ∧ field a b c k m z = 0) ↔
      (z 0 ∈ Ioo 0 1 ∧ z 1 = (1 - z 0) / c ∧ cubic a c k m (z 0) = 0) := by
  rw [field_eq_zero_iff]
  constructor
  · rintro ⟨hx, hy, h0, h1⟩
    have hx' : 1 - z 0 - c * z 1 = 0 := by
      unfold xDot at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h (mul_pos hb hx).ne'
      · exact h
    have hyz : z 1 = (1 - z 0) / c := by field_simp; linarith
    have hden : 1 + k * z 0 ≠ 0 := by positivity
    have hbr : 1 / (1 + k * z 0) - z 1 - a * z 0 - m * z 0 * z 1 = 0 := by
      unfold yDot at h1
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h hy.ne'
      · exact h
    rw [hyz, bracket_eq hc.ne' hden] at hbr
    refine ⟨⟨hx, ?_⟩, hyz, ?_⟩
    · have : 0 < (1 - z 0) / c := hyz ▸ hy
      have := (div_pos_iff_of_pos_right hc).1 this
      linarith
    · have hcd : c * (1 + k * z 0) ≠ 0 := mul_ne_zero hc.ne' hden
      have := div_eq_zero_iff.1 hbr
      rcases this with h | h
      · linarith
      · exact absurd h hcd
  · rintro ⟨⟨hx0, hx1⟩, hyz, hP⟩
    have hden : 1 + k * z 0 ≠ 0 := by positivity
    refine ⟨hx0, by rw [hyz]; exact div_pos (by linarith) hc, ?_, ?_⟩
    · unfold xDot
      rw [hyz]
      field_simp
      ring
    · unfold yDot
      have : 1 / (1 + k * z 0) - z 1 - a * z 0 - m * z 0 * z 1 = 0 := by
        rw [hyz, bracket_eq hc.ne' hden, hP]
        simp
      rw [this, mul_zero]

/-- The boundary equilibria are `(0, 0)`, `(1, 0)` and `(0, 1)`. -/
private theorem boundary_equilibrium_iff (hb : 0 < b) {x y : ℝ} (h : x = 0 ∨ y = 0) :
    field a b c k m ![x, y] = 0 ↔ (x, y) = (0, 0) ∨ (x, y) = (1, 0) ∨ (x, y) = (0, 1) := by
  rw [field_eq_zero_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq]
  unfold xDot yDot
  rcases h with rfl | rfl
  · simp only [mul_zero, zero_mul, true_and, mul_zero, sub_zero, div_one, add_zero,
      zero_ne_one, false_and, false_or]
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl) <;> norm_num
  · simp only [mul_zero, sub_zero, zero_mul, and_true, mul_zero]
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h hb.ne'
        · exact Or.inl h
      · exact Or.inr (Or.inl (by linarith))
    · rintro (rfl | rfl | ⟨-, h⟩) <;> norm_num at *

end Algebra

/-! ### The cubic -/

section Cubic

variable {a c k m : ℝ}

private theorem cubic_eq (a c k m x : ℝ) :
    cubic a c k m x = -(k * m * x ^ 3 + ((1 - a * c - m) * k + m) * x ^ 2 +
      (1 - a * c - k - m) * x + (c - 1)) := by
  unfold cubic; ring

/-- At a positive root of `P` with `c < 1`, `P` is decreasing: `P'(x) < 0`. -/
private theorem cubicDeriv_neg (hc1 : c < 1) (hk : 0 < k) (hm : 0 < m) {x : ℝ} (hx : 0 < x)
    (hP : cubic a c k m x = 0) :
    -3 * k * m * x ^ 2 + 2 * (k * (a * c - 1 + m) - m) * x + (a * c - 1 + m + k) < 0 := by
  rw [cubic_eq] at hP
  set A₁ := k * m
  set A₂ := (1 - a * c - m) * k + m
  set A₃ := 1 - a * c - k - m
  set A₄ := c - 1
  have hA₁ : 0 < A₁ := mul_pos hk hm
  have hA₄ : A₄ < 0 := by simp only [A₄]; linarith
  have hu : A₁ * x ^ 3 + A₂ * x ^ 2 + A₃ * x + A₄ = 0 := by linarith
  have hA : A₂ = (A₃ + k) * k + m := by simp only [A₂, A₃]; ring
  -- `u'(x) x = 2 A₁ x³ + A₂ x² - A₄ = A₁ x³ - A₃ x - 2 A₄` at the root
  have key : 0 < 3 * A₁ * x ^ 2 + 2 * A₂ * x + A₃ := by
    rcases le_or_gt 0 A₂ with h2 | h2
    · have : 0 < (3 * A₁ * x ^ 2 + 2 * A₂ * x + A₃) * x := by
        have e : (3 * A₁ * x ^ 2 + 2 * A₂ * x + A₃) * x = 2 * A₁ * x ^ 3 + A₂ * x ^ 2 - A₄ := by
          linear_combination hu
        have := mul_pos hA₁ (pow_pos hx 3)
        have := mul_nonneg h2 (sq_nonneg x)
        rw [e]; linarith
      exact pos_of_mul_pos_left this hx.le
    · have h3 : A₃ < 0 := by
        by_contra h3
        push Not at h3
        nlinarith
      have : 0 < (3 * A₁ * x ^ 2 + 2 * A₂ * x + A₃) * x := by
        have e : (3 * A₁ * x ^ 2 + 2 * A₂ * x + A₃) * x = A₁ * x ^ 3 - A₃ * x - 2 * A₄ := by
          linear_combination 2 * hu
        rw [e]; nlinarith
      exact pos_of_mul_pos_left this hx.le
  simp only [A₁, A₂, A₃] at key
  nlinarith

/-- For `c < 1`, `P` has at most one positive root. -/
private theorem cubic_root_unique (hc1 : c < 1) (hk : 0 < k) (hm : 0 < m) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (h₁ : cubic a c k m x₁ = 0) (h₂ : cubic a c k m x₂ = 0) :
    x₁ = x₂ := by
  by_contra hne
  rw [cubic_eq] at h₁ h₂
  set A₁ := k * m
  set A₂ := (1 - a * c - m) * k + m
  set A₃ := 1 - a * c - k - m
  set A₄ := c - 1
  have hA₁ : 0 < A₁ := mul_pos hk hm
  have hA₄ : A₄ < 0 := by simp only [A₄]; linarith
  have hu₁ : A₁ * x₁ ^ 3 + A₂ * x₁ ^ 2 + A₃ * x₁ + A₄ = 0 := by linarith
  have hu₂ : A₁ * x₂ ^ 3 + A₂ * x₂ ^ 2 + A₃ * x₂ + A₄ = 0 := by linarith
  have hA : A₂ = (A₃ + k) * k + m := by simp only [A₂, A₃]; ring
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hne
  rcases le_or_gt 0 A₂ with h2 | h2
  · have e : (x₁ - x₂) * (A₁ * x₁ * x₂ * (x₁ + x₂) + A₂ * x₁ * x₂ - A₄) = 0 := by
      linear_combination x₂ * hu₁ - x₁ * hu₂
    have hpos : 0 < A₁ * x₁ * x₂ * (x₁ + x₂) + A₂ * x₁ * x₂ - A₄ := by
      have := mul_pos (mul_pos (mul_pos hA₁ hx₁) hx₂) (add_pos hx₁ hx₂)
      have := mul_nonneg (mul_nonneg h2 hx₁.le) hx₂.le
      linarith
    exact hsub (by simpa [hpos.ne'] using e)
  · have h3 : A₃ < 0 := by
      by_contra h3
      push Not at h3
      nlinarith
    have e : (x₁ - x₂) * (A₁ * x₁ ^ 2 * x₂ ^ 2 - A₃ * x₁ * x₂ - A₄ * (x₁ + x₂)) = 0 := by
      linear_combination x₂ ^ 2 * hu₁ - x₁ ^ 2 * hu₂
    have hpos : 0 < A₁ * x₁ ^ 2 * x₂ ^ 2 - A₃ * x₁ * x₂ - A₄ * (x₁ + x₂) := by
      have h12 := mul_pos hx₁ hx₂
      have := mul_pos (mul_pos hA₁ (pow_pos hx₁ 2)) (pow_pos hx₂ 2)
      have := mul_pos (neg_pos.2 h3) h12
      have := mul_pos (neg_pos.2 hA₄) (add_pos hx₁ hx₂)
      nlinarith
    exact hsub (by simpa [hpos.ne'] using e)

/-- For `0 < c < 1` and `0 < k < 1 / a - 1`, `P` has exactly one root in `(0, 1)`. -/
private theorem cubic_existsUnique (ha : 0 < a) (hc : 0 < c) (hc1 : c < 1) (hk : 0 < k)
    (hm : 0 < m) (hks : k < 1 / a - 1) : ∃! x, x ∈ Ioo 0 1 ∧ cubic a c k m x = 0 := by
  have hak : a * (1 + k) < 1 := by
    have : 1 + k < 1 / a := by linarith
    rw [lt_div_iff₀ ha] at this; linarith
  have hcont : Continuous (cubic a c k m) := by unfold cubic; fun_prop
  have h0 : 0 < cubic a c k m 0 := by unfold cubic; simp; linarith
  have h1 : cubic a c k m 1 < 0 := by unfold cubic; nlinarith
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' (zero_le_one' ℝ) hcont.continuousOn ⟨h1, h0⟩
  exact ⟨x, ⟨hx, hx0⟩, fun y hy => cubic_root_unique hc1 hk hm hy.1.1 hx.1 hy.2 hx0⟩

end Cubic

/-! ### Linearization -/

section Linearization

variable {a b c k m : ℝ}

/-- `field` has Fréchet derivative `jacobian` wherever `1 + k x ≠ 0`. -/
private theorem hasFDerivAt_field (a b c k m x y : ℝ) (hd : 1 + k * x ≠ 0) :
    HasFDerivAt (field a b c k m)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian a b c k m x y))) ![x, y] := by
  have hX := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (![x, y] : Fin 2 → ℝ)
  have hY := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (![x, y] : Fin 2 → ℝ)
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · change HasFDerivAt (fun z : Fin 2 → ℝ => xDot b c (z 0) (z 1)) _ _
    simp only [xDot]
    refine (((hX.const_mul b).fun_mul ((hX.const_sub 1).fun_sub (hY.const_mul c)))).congr_fderiv ?_
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two, jacobian]
    ring
  · change HasFDerivAt (fun z : Fin 2 → ℝ => yDot a k m (z 0) (z 1)) _ _
    simp only [yDot, one_div]
    have hden : HasFDerivAt (fun z : Fin 2 → ℝ => 1 + k * z 0) _ (![x, y] : Fin 2 → ℝ) :=
      (hX.const_mul k).const_add 1
    have hinv : HasFDerivAt (fun z : Fin 2 → ℝ => (1 + k * z 0)⁻¹) _ (![x, y] : Fin 2 → ℝ) :=
      (hasDerivAt_inv (x := 1 + k * x) hd).comp_hasFDerivAt (![x, y] : Fin 2 → ℝ) hden
    refine (hY.fun_mul (((hinv.fun_sub hY).fun_sub (hX.const_mul a)).fun_sub
      ((hX.const_mul m).fun_mul hY))).congr_fderiv ?_
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two, jacobian]
    field_simp
    ring

/-- The complex eigenvalues of a triangular `2 × 2` real matrix are its diagonal entries. -/
private theorem mem_spectrum_triangular {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M 0 1 = 0 ∨ M 1 0 = 0) (z : ℂ) :
    z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔ z = (M 0 0 : ℂ) ∨ z = (M 1 1 : ℂ) := by
  rw [mem_spectrum_iff_isCharRoot, IsCharRoot, Matrix.trace_fin_two, Matrix.det_fin_two]
  have hprod : M 0 1 * M 1 0 = 0 := by rcases hM with h | h <;> simp [h]
  have e : z ^ 2 - ((M 0 0 + M 1 1 : ℝ) : ℂ) * z + ((M 0 0 * M 1 1 - M 0 1 * M 1 0 : ℝ) : ℂ) =
      (z - M 0 0) * (z - M 1 1) := by
    rw [hprod]; push_cast; ring
  rw [e, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The trace–determinant type of a triangular `2 × 2` real matrix with diagonal `α`, `δ`. -/
private theorem linearType_triangular {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M 0 1 = 0 ∨ M 1 0 = 0) :
    (M 0 0 < 0 → M 1 1 < 0 → linearType M.trace M.det = .stableNode) ∧
    (0 < M 0 0 → 0 < M 1 1 → linearType M.trace M.det = .unstableNode) ∧
    (M 0 0 * M 1 1 < 0 → linearType M.trace M.det = .saddle) := by
  have hprod : M 0 1 * M 1 0 = 0 := by rcases hM with h | h <;> simp [h]
  have htr : M.trace = M 0 0 + M 1 1 := Matrix.trace_fin_two M
  have hdet : M.det = M 0 0 * M 1 1 := by rw [Matrix.det_fin_two, hprod, sub_zero]
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h => ?_⟩
  · rw [linearType_eq_stableNode_iff, htr, hdet]
    exact ⟨mul_pos_of_neg_of_neg h1 h2, by linarith, by nlinarith [sq_nonneg (M 0 0 - M 1 1)]⟩
  · rw [linearType_eq_unstableNode_iff, htr, hdet]
    exact ⟨mul_pos h1 h2, by linarith, by nlinarith [sq_nonneg (M 0 0 - M 1 1)]⟩
  · rw [linearType_eq_saddle_iff, hdet]
    exact h

private theorem jacobian_E₀ (a b c k m : ℝ) : jacobian a b c k m 0 0 = !![b, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jacobian]

private theorem jacobian_E₁ (a b c k m : ℝ) :
    jacobian a b c k m 1 0 = !![-b, -(b * c); 0, 1 / (1 + k) - a] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jacobian]; ring

private theorem jacobian_E₂ (a b c k m : ℝ) :
    jacobian a b c k m 0 1 = !![b * (1 - c), 0; -(k + a + m), -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jacobian]; ring

/-- At a positive equilibrium `(x, (1 - x) / c)`, the entries of the Jacobian in terms of `x`. -/
private theorem jacobian_interior (hc : 0 < c) (hk : 0 ≤ k) {x : ℝ} (hx : 0 < x)
    (hP : cubic a c k m x = 0) :
    (jacobian a b c k m x ((1 - x) / c)).det =
        -(b * x * ((1 - x) / c) *
          (-3 * k * m * x ^ 2 + 2 * (k * (a * c - 1 + m) - m) * x + (a * c - 1 + m + k)) /
          (1 + k * x)) ∧
      (jacobian a b c k m x ((1 - x) / c)).trace = -(b * x) + a * x - 1 / (1 + k * x) ∧
      jacobian a b c k m x ((1 - x) / c) 0 1 * jacobian a b c k m x ((1 - x) / c) 1 0 =
        b * c * ((1 - x) / c) * ((1 + 2 * k * x) / (1 + k * x) ^ 2 - (1 - x) / c) := by
  have hden : 0 < 1 + k * x := by positivity
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [jacobian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_eq_zero]
    have e : b * (1 - 2 * x - c * ((1 - x) / c)) *
          (1 / (1 + k * x) - 2 * ((1 - x) / c) - a * x - 2 * m * x * ((1 - x) / c)) -
        -(b * c * x) * -((1 - x) / c * (k / (1 + k * x) ^ 2 + a + m * ((1 - x) / c))) -
        -(b * x * ((1 - x) / c) *
          (-3 * k * m * x ^ 2 + 2 * (k * (a * c - 1 + m) - m) * x + (a * c - 1 + m + k)) /
          (1 + k * x)) = b * x * (k + 1) / (c * (1 + k * x) ^ 2) * cubic a c k m x := by
      unfold cubic
      field_simp
      ring
    rw [e, hP, mul_zero]
  · rw [← sub_eq_zero]
    have e : b * (1 - 2 * x - c * ((1 - x) / c)) +
        (1 / (1 + k * x) - 2 * ((1 - x) / c) - a * x - 2 * m * x * ((1 - x) / c)) -
        (-(b * x) + a * x - 1 / (1 + k * x)) = -2 / (c * (1 + k * x)) * cubic a c k m x := by
      unfold cubic
      field_simp
      ring
    rw [e, hP, mul_zero]
  · rw [← sub_eq_zero]
    have e : -(b * c * x) * -((1 - x) / c * (k / (1 + k * x) ^ 2 + a + m * ((1 - x) / c))) -
        b * c * ((1 - x) / c) * ((1 + 2 * k * x) / (1 + k * x) ^ 2 - (1 - x) / c) =
        -(b * (x - 1)) / (c * (1 + k * x)) * cubic a c k m x := by
      unfold cubic
      field_simp
      ring
    rw [e, hP, mul_zero]

end Linearization

/-! ### Forward solutions: positivity, bounds and permanence -/

section Solutions

variable {a b c k m : ℝ} {γ : ℝ → Fin 2 → ℝ}

private theorem hasDerivAt_x (h : IsSolution a b c k m γ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => γ s 0) (xDot b c (γ t 0) (γ t 1)) t :=
  hasDerivAt_pi.1 (h t ht) 0

private theorem hasDerivAt_y (h : IsSolution a b c k m γ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => γ s 1) (yDot a k m (γ t 0) (γ t 1)) t :=
  hasDerivAt_pi.1 (h t ht) 1

private theorem continuousOn_coord (h : IsSolution a b c k m γ) (i : Fin 2) :
    ContinuousOn (fun s => γ s i) (Ici 0) := fun t ht =>
  (hasDerivAt_pi.1 (h t ht) i).continuousAt.continuousWithinAt

/-- Solutions with `x(0) > 0` keep `x > 0`. -/
private theorem x_pos (h : IsSolution a b c k m γ) (hx0 : 0 < γ 0 0) :
    ∀ t, 0 ≤ t → 0 < γ t 0 := by
  intro t ht
  refine MathlibExt.Analysis.ODE.BarrierDissipation.pos_of_hasDerivWithinAt_eq_mul
    (d := fun s => γ s 0) (g := fun s => b * (1 - γ s 0 - c * γ s 1)) ?_ (fun s hs => ?_) hx0 ht
  · exact continuousOn_const.mul ((continuousOn_const.sub (continuousOn_coord h 0)).sub
      (continuousOn_const.mul (continuousOn_coord h 1)))
  · have := (hasDerivAt_x h hs).hasDerivWithinAt (s := Ici 0)
    convert this using 1
    unfold xDot; ring

/-- Solutions with `x(0) > 0` and `y(0) > 0` keep `y > 0`. -/
private theorem y_pos (hk : 0 ≤ k) (h : IsSolution a b c k m γ) (hx0 : 0 < γ 0 0)
    (hy0 : 0 < γ 0 1) : ∀ t, 0 ≤ t → 0 < γ t 1 := by
  intro t ht
  have hx := x_pos h hx0
  refine MathlibExt.Analysis.ODE.BarrierDissipation.pos_of_hasDerivWithinAt_eq_mul
    (d := fun s => γ s 1)
    (g := fun s => 1 / (1 + k * γ s 0) - γ s 1 - a * γ s 0 - m * γ s 0 * γ s 1) ?_
    (fun s hs => ?_) hy0 ht
  · have hden : ContinuousOn (fun s => 1 + k * γ s 0) (Ici 0) :=
      continuousOn_const.add (continuousOn_const.mul (continuousOn_coord h 0))
    refine (((continuousOn_const.div hden fun s hs => ?_).sub (continuousOn_coord h 1)).sub
      (continuousOn_const.mul (continuousOn_coord h 0))).sub
      ((continuousOn_const.mul (continuousOn_coord h 0)).mul (continuousOn_coord h 1))
    have := hx s hs
    positivity
  · have := (hasDerivAt_y h hs).hasDerivWithinAt (s := Ici 0)
    convert this using 1
    unfold yDot; ring

/-- Solutions with `x(0), y(0) > 0` satisfy `x ≤ max (x 0) 1`. -/
private theorem x_le_max (hb : 0 < b) (hc : 0 < c) (hk : 0 ≤ k) (h : IsSolution a b c k m γ)
    (hx0 : 0 < γ 0 0) (hy0 : 0 < γ 0 1) : ∀ t, 0 ≤ t → γ t 0 ≤ max (γ 0 0) 1 := by
  have hx := x_pos h hx0
  have hy := y_pos hk h hx0 hy0
  refine MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub_Ici (L := 0)
    (fun t ht => hasDerivAt_x h ht) (le_max_left _ _) fun t ht hlt _ => ?_
  have h1 : 1 < γ t 0 := lt_of_le_of_lt (le_max_right _ _) hlt
  have hxt := hx t ht
  have hyt := hy t ht
  unfold xDot
  have hneg : 1 - γ t 0 - c * γ t 1 < 0 := by nlinarith
  have := mul_neg_of_pos_of_neg (mul_pos hb hxt) hneg
  linarith

/-- Solutions with `x(0), y(0) > 0` satisfy `y ≤ max (y 0) 1`. -/
private theorem y_le_max (ha : 0 ≤ a) (hk : 0 ≤ k) (hm : 0 ≤ m) (h : IsSolution a b c k m γ)
    (hx0 : 0 < γ 0 0) (hy0 : 0 < γ 0 1) : ∀ t, 0 ≤ t → γ t 1 ≤ max (γ 0 1) 1 := by
  have hx := x_pos h hx0
  have hy := y_pos hk h hx0 hy0
  refine MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub_Ici (L := 0)
    (fun t ht => hasDerivAt_y h ht) (le_max_left _ _) fun t ht hlt _ => ?_
  have h1 : 1 < γ t 1 := lt_of_le_of_lt (le_max_right _ _) hlt
  have hxt := hx t ht
  have hyt := hy t ht
  have hinv : 1 / (1 + k * γ t 0) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  unfold yDot
  have : 1 / (1 + k * γ t 0) - γ t 1 - a * γ t 0 - m * γ t 0 * γ t 1 < 0 := by
    nlinarith [mul_nonneg ha hxt.le, mul_nonneg (mul_nonneg hm hxt.le) hyt.le]
  nlinarith

/-- Eventually `x ≤ 1 + ε` and `y ≤ 1 + ε`. -/
private theorem eventually_le_one_add (hb : 0 < b) (hc : 0 < c) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (hm : 0 ≤ m) (h : IsSolution a b c k m γ) (hx0 : 0 < γ 0 0) (hy0 : 0 < γ 0 1) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ t in atTop, γ t 0 ≤ 1 + ε ∧ γ t 1 ≤ 1 + ε := by
  have hx := x_pos h hx0
  have hy := y_pos hk h hx0 hy0
  have hX : ∀ᶠ t in atTop, γ t 0 ≤ 1 + ε := by
    refine MathlibExt.Analysis.ODE.BarrierDissipation.eventually_le_of_deriv_le (t₀ := 0)
      (c := b * ε) (by positivity) (fun t ht => hasDerivAt_x h ht.le) fun t ht hle => ?_
    have hxt := hx t ht.le
    have hyt := hy t ht.le
    unfold xDot
    have h1 : 1 - γ t 0 - c * γ t 1 ≤ -ε := by nlinarith
    have h2 : b * γ t 0 * (1 - γ t 0 - c * γ t 1) ≤ b * γ t 0 * (-ε) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (show 1 ≤ γ t 0 by linarith) (mul_pos hb hε).le
    linarith
  have hY : ∀ᶠ t in atTop, γ t 1 ≤ 1 + ε := by
    refine MathlibExt.Analysis.ODE.BarrierDissipation.eventually_le_of_deriv_le (t₀ := 0)
      (c := ε) hε (fun t ht => hasDerivAt_y h ht.le) fun t ht hle => ?_
    have hxt := hx t ht.le
    have hyt := hy t ht.le
    have hinv : 1 / (1 + k * γ t 0) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    unfold yDot
    have h1 : 1 / (1 + k * γ t 0) - γ t 1 - a * γ t 0 - m * γ t 0 * γ t 1 ≤ -ε := by
      nlinarith [mul_nonneg ha hxt.le, mul_nonneg (mul_nonneg hm hxt.le) hyt.le]
    nlinarith
  exact hX.and hY

/-- Eventually `x ≥ 1 - c - ε`. -/
private theorem eventually_x_ge (hb : 0 < b) (hc : 0 < c) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (hm : 0 ≤ m) (h : IsSolution a b c k m γ) (hx0 : 0 < γ 0 0) (hy0 : 0 < γ 0 1) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ t in atTop, 1 - c - ε ≤ γ t 0 := by
  have hx := x_pos h hx0
  have hy := y_pos hk h hx0 hy0
  rcases le_or_gt (1 - c - ε) 0 with hL | hL
  · exact eventually_atTop.2 ⟨0, fun t ht => hL.trans (hx t ht).le⟩
  set δ := ε / (2 * c) with hδ
  have hδpos : 0 < δ := by positivity
  have hcδ : c * δ = ε / 2 := by rw [hδ]; field_simp
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (eventually_le_one_add hb hc ha hk hm h hx0 hy0 hδpos)
  set t₀ := max T 0
  have hlog := MathlibExt.Analysis.ODE.BarrierDissipation.eventually_ge_of_deriv_ge
    (f := fun s => Real.log (γ s 0)) (f' := fun s => b * (1 - γ s 0 - c * γ s 1)) (t₀ := t₀)
    (L := Real.log (1 - c - ε)) (c := b * (ε / 2)) (by positivity)
    (fun t ht => by
      have ht0 : 0 ≤ t := (le_max_right T 0).trans ht.le
      have := (hasDerivAt_x h ht0).log (hx t ht0).ne'
      convert this using 1
      have hne := (hx t ht0).ne'
      unfold xDot
      field_simp)
    (fun t ht hle => by
      have ht0 : 0 ≤ t := (le_max_right T 0).trans ht.le
      have hxle : γ t 0 ≤ 1 - c - ε := (Real.log_le_log_iff (hx t ht0) hL).1 hle
      have hyle : γ t 1 ≤ 1 + δ := (hT t ((le_max_left T 0).trans ht.le)).2
      have : c * γ t 1 ≤ c * (1 + δ) := mul_le_mul_of_nonneg_left hyle hc.le
      have : ε / 2 ≤ 1 - γ t 0 - c * γ t 1 := by nlinarith
      exact mul_le_mul_of_nonneg_left this hb.le)
  filter_upwards [hlog, eventually_ge_atTop 0] with t ht ht0
  exact (Real.log_le_log_iff hL (hx t ht0)).1 ht

/-- Eventually `y ≥ (1 / (1 + k) - a) / (1 + m) - ε`. -/
private theorem eventually_y_ge (hb : 0 < b) (hc : 0 < c) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (hm : 0 ≤ m) (h : IsSolution a b c k m γ) (hx0 : 0 < γ 0 0) (hy0 : 0 < γ 0 1) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ t in atTop, (1 / (1 + k) - a) / (1 + m) - ε ≤ γ t 1 := by
  have hx := x_pos h hx0
  have hy := y_pos hk h hx0 hy0
  set L := (1 / (1 + k) - a) / (1 + m) - ε with hLdef
  rcases le_or_gt L 0 with hL | hL
  · exact eventually_atTop.2 ⟨0, fun t ht => hL.trans (hy t ht).le⟩
  -- the lower rate bound at `x ≤ 1 + δ`, `y ≤ L` is close to `ε (1 + m)` for small `δ`
  set φ : ℝ → ℝ := fun δ => 1 / (1 + k * (1 + δ)) - a * (1 + δ) - L * (1 + m * (1 + δ))
    with hφ
  have hφc : ContinuousAt φ 0 := by
    have : (1 : ℝ) + k * (1 + 0) ≠ 0 := by positivity
    simp only [hφ]
    fun_prop (disch := assumption)
  have hφ0 : φ 0 = ε * (1 + m) := by
    simp only [hφ, hLdef]
    field_simp
    ring
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), ε * (1 + m) / 2 < φ δ :=
    hφc.eventually (lt_mem_nhds (by rw [hφ0]; linarith [mul_pos hε (by linarith : (0:ℝ) < 1 + m)]))
  obtain ⟨δ, hδφ, hδpos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (eventually_le_one_add hb hc ha hk hm h hx0 hy0 (show (0 : ℝ) < δ from hδpos))
  set t₀ := max T 0
  have hlog := MathlibExt.Analysis.ODE.BarrierDissipation.eventually_ge_of_deriv_ge
    (f := fun s => Real.log (γ s 1))
    (f' := fun s => 1 / (1 + k * γ s 0) - γ s 1 - a * γ s 0 - m * γ s 0 * γ s 1) (t₀ := t₀)
    (L := Real.log L) (c := ε * (1 + m) / 2) (by positivity)
    (fun t ht => by
      have ht0 : 0 ≤ t := (le_max_right T 0).trans ht.le
      have := (hasDerivAt_y h ht0).log (hy t ht0).ne'
      convert this using 1
      have hne := (hy t ht0).ne'
      unfold yDot
      field_simp)
    (fun t ht hle => by
      have ht0 : 0 ≤ t := (le_max_right T 0).trans ht.le
      have hxt := hx t ht0
      have hyt := hy t ht0
      have hyle : γ t 1 ≤ L := (Real.log_le_log_iff hyt hL).1 hle
      have hxle : γ t 0 ≤ 1 + δ := (hT t ((le_max_left T 0).trans ht.le)).1
      have h1 : 1 / (1 + k * (1 + δ)) ≤ 1 / (1 + k * γ t 0) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h2 : a * γ t 0 ≤ a * (1 + δ) := mul_le_mul_of_nonneg_left hxle ha
      have h3 : m * γ t 0 * γ t 1 ≤ m * (1 + δ) * L :=
        mul_le_mul (mul_le_mul_of_nonneg_left hxle hm) hyle hyt.le (by positivity)
      have h4 : φ δ ≤ 1 / (1 + k * γ t 0) - γ t 1 - a * γ t 0 - m * γ t 0 * γ t 1 := by
        simp only [hφ]
        nlinarith
      linarith)
  filter_upwards [hlog, eventually_ge_atTop 0] with t ht ht0
  exact (Real.log_le_log_iff hL (hy t ht0)).1 ht

end Solutions

/-! ### Existence of solutions, convergence and stability -/

section Dynamics

variable {a b c k m : ℝ} {γ : ℝ → Fin 2 → ℝ}

private theorem vec_eq (z : Fin 2 → ℝ) : z = ![z 0, z 1] := by
  funext i; fin_cases i <;> rfl

/-- `field` is `C¹` where `1 + k x > 0`. -/
private theorem contDiffOn_field (a b c k m : ℝ) :
    ContDiffOn ℝ 1 (field a b c k m) {z | 0 < 1 + k * z 0} := by
  refine contDiffOn_pi.2 fun i => ?_
  fin_cases i
  · change ContDiffOn ℝ 1 (fun z : Fin 2 → ℝ => xDot b c (z 0) (z 1)) _
    unfold xDot
    fun_prop
  · change ContDiffOn ℝ 1 (fun z : Fin 2 → ℝ => yDot a k m (z 0) (z 1)) _
    unfold yDot
    have : ∀ z ∈ {z : Fin 2 → ℝ | 0 < 1 + k * z 0}, 1 + k * z 0 ≠ 0 := fun z hz => ne_of_gt hz
    fun_prop (disch := assumption)

/-- From every nonnegative initial state a forward solution exists. -/
private theorem exists_solution (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hm : 0 ≤ m) {z₀ : Fin 2 → ℝ} (hz₀ : 0 ≤ z₀) :
    ∃ γ, IsSolution a b c k m γ ∧ γ 0 = z₀ := by
  set M : ℝ := max 1 (max (z₀ 0) (z₀ 1)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hbox : Icc (0 : Fin 2 → ℝ) (fun _ => M) ⊆ {z | 0 < 1 + k * z 0} := fun z hz => by
    have : 0 ≤ z 0 := hz.1 0
    change 0 < 1 + k * z 0
    positivity
  obtain ⟨K, hK⟩ := ((contDiffOn_field a b c k m).mono hbox).exists_lipschitzOnWith one_ne_zero
    (convex_Icc _ _) isCompact_Icc
  have hlohi : (0 : Fin 2 → ℝ) ≤ fun _ => M := fun _ => by simp only [Pi.zero_apply]; linarith
  have hz₀box : z₀ ∈ Icc (0 : Fin 2 → ℝ) (fun _ => M) := by
    refine ⟨hz₀, fun i => ?_⟩
    fin_cases i
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨γ, hγ0, -, hγ⟩ := MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc hlohi hK
    (fun y hy i => by
      have hy0 : 0 ≤ y 0 := hy.1 0
      have hy1 : 0 ≤ y 1 := hy.1 1
      fin_cases i
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · change 0 ≤ xDot b c (y 0) (y 1)
          have h' : y 0 = 0 := h
          simp [xDot, h']
        · change xDot b c (y 0) (y 1) ≤ 0
          have h' : y 0 = M := h
          unfold xDot
          rw [h']
          have : 1 - M - c * y 1 ≤ 0 := by nlinarith
          have := mul_nonneg hb (le_trans zero_le_one hM1)
          nlinarith
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · change 0 ≤ yDot a k m (y 0) (y 1)
          have h' : y 1 = 0 := h
          simp [yDot, h']
        · change yDot a k m (y 0) (y 1) ≤ 0
          have h' : y 1 = M := h
          unfold yDot
          rw [h']
          have hinv : 1 / (1 + k * y 0) ≤ 1 := by
            rw [div_le_one (by positivity)]; nlinarith
          have : 1 / (1 + k * y 0) - M - a * y 0 - m * y 0 * M ≤ 0 := by
            nlinarith [mul_nonneg ha hy0, mul_nonneg (mul_nonneg hm hy0) (le_trans zero_le_one hM1)]
          nlinarith) 0 hz₀box
  exact ⟨γ, fun t ht => hγ t ht, hγ0⟩

/-- The field is competitive on the open positive quadrant. -/
private theorem competitive (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hk : 0 ≤ k) (hm : 0 ≤ m) :
    ∀ z ∈ {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1},
      fderiv ℝ (field a b c k m) z (Pi.single 1 1) 0 ≤ 0 ∧
        fderiv ℝ (field a b c k m) z (Pi.single 0 1) 1 ≤ 0 := by
  intro z hz
  have hd : 1 + k * z 0 ≠ 0 := by have := hz.1; positivity
  have hf := hasFDerivAt_field a b c k m (z 0) (z 1) hd
  rw [← vec_eq z] at hf
  rw [hf.fderiv]
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
  have e₁ : Matrix.mulVec (jacobian a b c k m (z 0) (z 1)) (Pi.single 1 1) 0 = -(b * c * z 0) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, jacobian]
  have e₂ : Matrix.mulVec (jacobian a b c k m (z 0) (z 1)) (Pi.single 0 1) 1 =
      -(z 1 * (k / (1 + k * z 0) ^ 2 + a + m * z 1)) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, jacobian]
  rw [e₁, e₂]
  have := hz.1
  have := hz.2
  constructor <;> simp only [neg_nonpos] <;> positivity

/-- A continuous positive function that is eventually at least `η > 0` has a positive lower
bound on `[0, ∞)`. -/
private theorem exists_pos_lower_bound {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < f t) {η : ℝ} (hη : 0 < η) (hev : ∀ᶠ t in atTop, η ≤ f t) :
    ∃ δ > 0, ∀ t, 0 ≤ t → δ ≤ f t := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (le_max_right T 0))
    (hf.mono (Icc_subset_Ici_self : Icc (0 : ℝ) (max T 0) ⊆ Ici 0))
  refine ⟨min η (f s), lt_min hη (hpos s hs.1), fun t ht => ?_⟩
  rcases le_or_gt t (max T 0) with h | h
  · exact (min_le_right _ _).trans (hmin ⟨ht, h⟩)
  · exact (min_le_left _ _).trans (hT t ((le_max_left T 0).trans h.le))

/-- Under `0 < c < 1` and `0 < k < 1 / a - 1`, every solution from the open positive quadrant
converges to the positive equilibrium. -/
private theorem tendsto_E₂ (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1) (hk : 0 < k)
    (hm : 0 < m) (hks : k < 1 / a - 1) {xs : ℝ} (hxs : xs ∈ Ioo 0 1)
    (hP : cubic a c k m xs = 0) (h : IsSolution a b c k m γ) (hx0 : 0 < γ 0 0)
    (hy0 : 0 < γ 0 1) : Tendsto γ atTop (𝓝 ![xs, (1 - xs) / c]) := by
  have hx := x_pos h hx0
  have hy := y_pos hk.le h hx0 hy0
  have hak : a < 1 / (1 + k) := by
    rw [lt_div_iff₀ (by positivity)]
    have : 1 + k < 1 / a := by linarith
    rw [lt_div_iff₀ ha] at this; linarith
  set ℓ := (1 / (1 + k) - a) / (1 + m) with hℓ
  have hℓpos : 0 < ℓ := div_pos (by linarith) (by linarith)
  -- uniform positive lower bounds
  obtain ⟨δx, hδx, hδxle⟩ := exists_pos_lower_bound (continuousOn_coord h 0) hx
    (η := (1 - c) / 2) (by linarith) (by
      filter_upwards [eventually_x_ge hb hc ha.le hk.le hm.le h hx0 hy0
        (show (0 : ℝ) < (1 - c) / 2 by linarith)] with t ht
      linarith)
  obtain ⟨δy, hδy, hδyle⟩ := exists_pos_lower_bound (continuousOn_coord h 1) hy
    (η := ℓ / 2) (by linarith) (by
      filter_upwards [eventually_y_ge hb hc ha.le hk.le hm.le h hx0 hy0
        (show (0 : ℝ) < ℓ / 2 by linarith)] with t ht
      linarith)
  set δ := min δx δy
  set M := max (max (γ 0 0) 1) (max (γ 0 1) 1)
  set K : Set (Fin 2 → ℝ) := Icc (fun _ => δ) (fun _ => M) with hK
  have hKU : K ⊆ {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1} := fun z hz =>
    ⟨lt_of_lt_of_le (lt_min hδx hδy) (hz.1 0), lt_of_lt_of_le (lt_min hδx hδy) (hz.1 1)⟩
  have hγK : ∀ t, 0 ≤ t → γ t ∈ K := by
    intro t ht
    refine ⟨fun i => ?_, fun i => ?_⟩
    · fin_cases i
      · exact (min_le_left _ _).trans (hδxle t ht)
      · exact (min_le_right _ _).trans (hδyle t ht)
    · fin_cases i
      · exact (x_le_max hb hc hk.le h hx0 hy0 t ht).trans (le_max_left _ _)
      · exact (y_le_max ha.le hk.le hm.le h hx0 hy0 t ht).trans (le_max_right _ _)
  have hU : IsOpen {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1} :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt continuous_const (continuous_apply 1))
  have hUW : {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1} ⊆ {z | 0 < 1 + k * z 0} := fun z hz => by
    have := hz.1
    change 0 < 1 + k * z 0
    positivity
  obtain ⟨p, hpK, hp0, hlim⟩ :=
    MathlibExt.Analysis.ODE.PlanarCompetitive.exists_tendsto_of_competitive hU
      ((contDiffOn_field a b c k m).mono hUW) (competitive ha.le hb.le hc.le hk.le hm.le)
    isCompact_Icc hKU (fun t ht => h t ht) hγK
  obtain ⟨hpx, hpy⟩ := hKU hpK
  obtain ⟨hpI, hpyeq, hpP⟩ := (pos_equilibrium_iff hb hc hk.le p).1 ⟨hpx, hpy, hp0⟩
  have hpxs : p 0 = xs := cubic_root_unique hc1 hk hm hpI.1 hxs.1 hpP hP
  have : p = ![xs, (1 - xs) / c] := by
    rw [vec_eq p, hpyeq, hpxs]
  rwa [this] at hlim

/-- An equilibrium with Hurwitz Jacobian is Lyapunov stable. -/
private theorem isLyapunovStable_of_isHurwitz {x y : ℝ} (hd : 1 + k * x ≠ 0)
    (hP : field a b c k m ![x, y] = 0) (hJ : (jacobian a b c k m x y).IsHurwitz) :
    ∀ ε > 0, ∃ δ > 0, ∀ γ, IsSolution a b c k m γ → ‖γ 0 - ![x, y]‖ < δ →
      ∀ t, 0 ≤ t → ‖γ t - ![x, y]‖ < ε := by
  obtain ⟨δ, C, α, hδ, hC, hα, hdecay⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt hP
      (hasFDerivAt_field a b c k m x y hd) hJ
  intro ε hε
  refine ⟨min δ (ε / (2 * C)), by positivity, fun γ hγ h0 t ht => ?_⟩
  have h1 := hdecay γ hγ (lt_of_lt_of_le h0 (min_le_left _ _)) t ht
  have h2 : Real.exp (-(α * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h3 : ‖γ 0 - ![x, y]‖ < ε / (2 * C) := lt_of_lt_of_le h0 (min_le_right _ _)
  have h4 : C * ‖γ 0 - ![x, y]‖ < ε / 2 := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)] at h3; nlinarith
  have h5 : C * Real.exp (-(α * t)) * ‖γ 0 - ![x, y]‖ ≤ C * ‖γ 0 - ![x, y]‖ := by
    have := norm_nonneg (γ 0 - ![x, y])
    calc C * Real.exp (-(α * t)) * ‖γ 0 - ![x, y]‖
        = C * ‖γ 0 - ![x, y]‖ * Real.exp (-(α * t)) := by ring
      _ ≤ C * ‖γ 0 - ![x, y]‖ * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C * ‖γ 0 - ![x, y]‖ := mul_one _
  linarith

/-- The Dulac function `1 / (x y)`: the scaled field has negative divergence
`-b / y - (1 + m x) / x` on the open positive quadrant. -/
private theorem dulac (hb : 0 < b) (hm : 0 ≤ m) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun s => xDot b c s y / (s * y)) (-(b / y)) x ∧
      HasDerivAt (fun s => yDot a k m x s / (x * s)) (-((1 + m * x) / x)) y ∧
      -(b / y) - (1 + m * x) / x < 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : HasDerivAt (fun s => b * (1 - s - c * y) / y) (-(b / y)) x := by
      have := (((hasDerivAt_id' x).const_sub 1).sub_const (c * y)).const_mul b |>.div_const y
      convert this using 1; ring
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with s hs
    unfold xDot
    field_simp
  · have h : HasDerivAt (fun s => (1 / (1 + k * x) - s - a * x - m * x * s) / x)
        (-((1 + m * x) / x)) y := by
      have := ((((hasDerivAt_id' y).const_sub (1 / (1 + k * x))).sub_const (a * x)).sub
        ((hasDerivAt_id' y).const_mul (m * x))).div_const x
      convert this using 1; ring
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hy] with s hs
    unfold yDot
    field_simp
  · have h1 : 0 < b / y := div_pos hb hy
    have h2 : 0 < (1 + m * x) / x := div_pos (by positivity) hx
    linarith

/-- Solutions in the open positive quadrant are not periodic unless constant. -/
private theorem eq_of_periodic (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) (hk : 0 ≤ k) (hm : 0 ≤ m)
    (h : IsSolution a b c k m γ) (hx0 : 0 < γ 0 0) (hy0 : 0 < γ 0 1) {T : ℝ} (hT : 0 < T)
    (hper : ∀ t, 0 ≤ t → γ (t + T) = γ t) : ∀ t, 0 ≤ t → γ t = γ 0 := by
  have hU : IsOpen {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1} :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt continuous_const (continuous_apply 1))
  have hUW : {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1} ⊆ {z | 0 < 1 + k * z 0} := fun z hz => by
    have := hz.1
    change 0 < 1 + k * z 0
    positivity
  exact MathlibExt.Analysis.ODE.PlanarCompetitive.eq_of_periodic_of_competitive hU
    ((contDiffOn_field a b c k m).mono hUW) (competitive ha hb.le hc.le hk hm)
    (fun t ht => h t ht) (fun t ht => ⟨x_pos h hx0 t ht, y_pos hk h hx0 hy0 t ht⟩) hT hper

end Dynamics

/-! ### Local structure of a fold -/

section Fold

-- The divided difference of three roots of a cubic: if `x₁, x₂, x₃` are distinct roots of
-- `A x³ + B x² + C x + D`, then `A (x₁ + x₂ + x₃) + B = 0`.
private theorem cubic_three_roots {A B C D x₁ x₂ x₃ : ℝ} (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃)
    (h₂₃ : x₂ ≠ x₃) (r₁ : A * x₁ ^ 3 + B * x₁ ^ 2 + C * x₁ + D = 0)
    (r₂ : A * x₂ ^ 3 + B * x₂ ^ 2 + C * x₂ + D = 0)
    (r₃ : A * x₃ ^ 3 + B * x₃ ^ 2 + C * x₃ + D = 0) : A * (x₁ + x₂ + x₃) + B = 0 := by
  have e₁₂ : (x₁ - x₂) * (A * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) + B * (x₁ + x₂) + C) = 0 := by
    linear_combination r₁ - r₂
  have e₁₃ : (x₁ - x₃) * (A * (x₁ ^ 2 + x₁ * x₃ + x₃ ^ 2) + B * (x₁ + x₃) + C) = 0 := by
    linear_combination r₁ - r₃
  have s₁₂ := (mul_eq_zero.1 e₁₂).resolve_left (sub_ne_zero.2 h₁₂)
  have s₁₃ := (mul_eq_zero.1 e₁₃).resolve_left (sub_ne_zero.2 h₁₃)
  have e : (x₂ - x₃) * (A * (x₁ + x₂ + x₃) + B) = 0 := by linear_combination s₁₂ - s₁₃
  exact (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 h₂₃)

/-- **Local fold, convex case.** Let `p μ x = (x - E)² (α + β (x - E)) + μ w(x)` with
`w(x) = x (1 - x) (1 + k x)`, `α > 0`, and `r`, `ε` small. For `|μ| < ε`, the roots of `p μ` with
`|x - E| < r` are: only `E` for `μ = 0`; none for `μ > 0`; and exactly two, `x₁ < E < x₂`, for
`μ < 0`, where the derivative `d μ` of `p μ` is negative at `x₁` and positive at `x₂`. -/
private theorem local_fold_pos {E r ε α β k : ℝ} (hk : 0 ≤ k) (hE0 : 0 < E) (hE1 : E < 1)
    (hα : 0 < α) (hr : 0 < r) (hrE : r ≤ E) (hrE1 : r ≤ 1 - E) (hβr : 6 * |β| * r ≤ α)
    (hε : 0 < ε) (hεk : 4 * (4 * k + 1) * ε ≤ α) (hεr : 16 * (1 + k) * ε ≤ α * r ^ 2)
    (p d : ℝ → ℝ → ℝ)
    (hp : ∀ μ x, p μ x = (x - E) ^ 2 * (α + β * (x - E)) + μ * (x * (1 - x) * (1 + k * x)))
    (hd : ∀ μ x, d μ x = 2 * (x - E) * (α + β * (x - E)) + β * (x - E) ^ 2 +
      μ * (-3 * k * x ^ 2 + 2 * (k - 1) * x + 1)) (μ : ℝ) (hμ : |μ| < ε) :
    (μ = 0 → ∀ x, |x - E| < r → (p μ x = 0 ↔ x = E)) ∧
    (0 < μ → ∀ x, |x - E| < r → p μ x ≠ 0) ∧
    (μ < 0 → ∃ x₁ x₂, x₁ < x₂ ∧ |x₁ - E| < r ∧ |x₂ - E| < r ∧ p μ x₁ = 0 ∧ p μ x₂ = 0 ∧
      (∀ x, |x - E| < r → p μ x = 0 → x = x₁ ∨ x = x₂) ∧ d μ x₁ < 0 ∧ 0 < d μ x₂) := by
  have hβ : ∀ x, |x - E| < r → α / 2 < α + β * (x - E) := by
    intro x hx
    have h1 : |β * (x - E)| ≤ |β| * r := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx.le (abs_nonneg β)
    have h2 := neg_abs_le (β * (x - E))
    nlinarith [abs_nonneg β]
  have hx01 : ∀ x, |x - E| < r → 0 < x ∧ x < 1 := by
    intro x hx
    have := abs_lt.1 hx
    constructor <;> linarith
  have hw : ∀ x, |x - E| < r →
      0 < x * (1 - x) * (1 + k * x) ∧ x * (1 - x) * (1 + k * x) ≤ 1 + k := by
    intro x hx
    obtain ⟨h0, h1⟩ := hx01 x hx
    have h1' : 0 < 1 - x := by linarith
    refine ⟨by positivity, ?_⟩
    have : x * (1 - x) ≤ 1 := by nlinarith
    have : 1 + k * x ≤ 1 + k := by nlinarith
    calc x * (1 - x) * (1 + k * x) ≤ 1 * (1 + k) := by
          apply mul_le_mul ‹_› ‹_› (by positivity) zero_le_one
      _ = 1 + k := one_mul _
  -- the second-derivative bound: `α (3 A x + B) ≥ α² / 4` on the interval
  have hsec : ∀ x, |x - E| < r → α / 4 ≤
      α + 3 * β * (x - E) + μ * (k - 1 - 3 * k * x) := by
    intro x hx
    obtain ⟨h0, h1⟩ := hx01 x hx
    have h2 : |3 * β * (x - E)| ≤ 3 * |β| * r := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
      exact mul_le_mul_of_nonneg_left hx.le (by positivity)
    have h3 : |μ * (k - 1 - 3 * k * x)| ≤ ε * (4 * k + 1) := by
      rw [abs_mul]
      have : |k - 1 - 3 * k * x| ≤ 4 * k + 1 := by
        rw [abs_le]; constructor <;> nlinarith
      exact mul_le_mul hμ.le this (abs_nonneg _) hε.le
    have := neg_abs_le (3 * β * (x - E))
    have := neg_abs_le (μ * (k - 1 - 3 * k * x))
    nlinarith [abs_nonneg β]
  refine ⟨fun hμ0 x hx => ?_, fun hμ0 x hx => ?_, fun hμ0 => ?_⟩
  · rw [hp, hμ0, zero_mul, add_zero]
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
      · linarith [hβ x hx]
    · rintro rfl; simp
  · rw [hp]
    have h1 := hβ x hx
    have h2 := (hw x hx).1
    have : 0 ≤ (x - E) ^ 2 * (α + β * (x - E)) := mul_nonneg (sq_nonneg _) (by linarith)
    have : 0 < μ * (x * (1 - x) * (1 + k * x)) := mul_pos hμ0 h2
    linarith
  · -- the endpoints `E ± r / 2` have `p > 0`, the centre has `p < 0`
    have hr2 : |E - r / 2 - E| < r := by rw [abs_lt]; constructor <;> linarith
    have hr2' : |E + r / 2 - E| < r := by rw [abs_lt]; constructor <;> linarith
    have hE : |E - E| < r := by simpa using hr
    have hend : ∀ x, |x - E| = r / 2 → 0 < p μ x := by
      intro x hx
      have hx' : |x - E| < r := by rw [hx]; linarith
      rw [hp]
      have h1 := hβ x hx'
      have hsq : (x - E) ^ 2 = r ^ 2 / 4 := by
        rw [← sq_abs, hx]; ring
      have h2 := hw x hx'
      have h3 : |μ * (x * (1 - x) * (1 + k * x))| ≤ ε * (1 + k) := by
        rw [abs_mul, abs_of_pos h2.1]
        exact mul_le_mul hμ.le h2.2 h2.1.le hε.le
      have h4 := neg_abs_le (μ * (x * (1 - x) * (1 + k * x)))
      rw [hsq]
      nlinarith
    have hpE : p μ E < 0 := by
      rw [hp]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        zero_add]
      exact mul_neg_of_neg_of_pos hμ0 (hw E hE).1
    have hcont : Continuous (p μ) := by
      have : p μ = fun x => (x - E) ^ 2 * (α + β * (x - E)) + μ * (x * (1 - x) * (1 + k * x)) :=
        funext (hp μ)
      rw [this]; fun_prop
    obtain ⟨x₁, hx₁, hx₁0⟩ := intermediate_value_Ioo' (by linarith : E - r / 2 ≤ E)
      hcont.continuousOn ⟨hpE, hend _ (by rw [abs_of_neg (by linarith)]; ring)⟩
    obtain ⟨x₂, hx₂, hx₂0⟩ := intermediate_value_Ioo (by linarith : E ≤ E + r / 2)
      hcont.continuousOn ⟨hpE, hend _ (by rw [abs_of_pos (by linarith)]; ring)⟩
    have hx₁r : |x₁ - E| < r := by rw [abs_lt]; constructor <;> linarith [hx₁.1, hx₁.2]
    have hx₂r : |x₂ - E| < r := by rw [abs_lt]; constructor <;> linarith [hx₂.1, hx₂.2]
    -- coefficients of `p μ` as a cubic in `x`
    set A := β - k * μ
    set B := α - 3 * β * E + μ * (k - 1)
    set C := -2 * E * α + 3 * β * E ^ 2 + μ
    set D := E ^ 2 * (α - β * E)
    have hcoef : ∀ x, p μ x = A * x ^ 3 + B * x ^ 2 + C * x + D := fun x => by
      rw [hp]; ring
    have hdcoef : ∀ x, d μ x = 3 * A * x ^ 2 + 2 * B * x + C := fun x => by
      rw [hd]; ring
    have hAB : ∀ x, |x - E| < r → α / 4 ≤ 3 * A * x + B := fun x hx => by
      have := hsec x hx
      simp only [A, B]
      linarith
    refine ⟨x₁, x₂, by linarith [hx₁.2, hx₂.1], hx₁r, hx₂r, hx₁0, hx₂0, fun x hx hx0 => ?_,
      ?_, ?_⟩
    · by_contra hne
      push Not at hne
      have h12 : x₁ ≠ x₂ := by linarith [hx₁.2, hx₂.1]
      have key := cubic_three_roots hne.1 hne.2 h12 ((hcoef x).symm.trans hx0)
        ((hcoef x₁).symm.trans hx₁0) ((hcoef x₂).symm.trans hx₂0)
      have hmean : |(x + x₁ + x₂) / 3 - E| < r := by
        rw [abs_lt] at hx hx₁r hx₂r ⊢; constructor <;> linarith
      have := hAB _ hmean
      have : 3 * A * ((x + x₁ + x₂) / 3) + B = A * (x + x₁ + x₂) + B := by ring
      linarith
    · -- `d μ x₁ = p μ E / (E - x₁) - (E - x₁) (A (E + 2 x₁) + B)`
      have hlt : 0 < E - x₁ := by linarith [hx₁.2]
      have e : (E - x₁) * d μ x₁ = p μ E - (E - x₁) ^ 2 * (3 * A * ((E + 2 * x₁) / 3) + B) := by
        have h0 := (hcoef x₁).symm.trans hx₁0
        rw [hdcoef, hcoef E]
        linear_combination (-1 : ℝ) * h0
      have hm : |(E + 2 * x₁) / 3 - E| < r := by
        rw [abs_lt] at hx₁r ⊢; constructor <;> linarith
      have h1 := hAB _ hm
      have h2 : 0 < (E - x₁) ^ 2 * (3 * A * ((E + 2 * x₁) / 3) + B) :=
        mul_pos (by positivity) (by linarith)
      have h3 : (E - x₁) * d μ x₁ < 0 := by rw [e]; linarith
      exact neg_of_mul_neg_right h3 hlt.le
    · have hlt : 0 < x₂ - E := by linarith [hx₂.1]
      have e : (x₂ - E) * d μ x₂ = -p μ E + (x₂ - E) ^ 2 * (3 * A * ((E + 2 * x₂) / 3) + B) := by
        rw [hdcoef, hcoef E]
        have h0 := (hcoef x₂).symm.trans hx₂0
        linear_combination h0
      have hm : |(E + 2 * x₂) / 3 - E| < r := by
        rw [abs_lt] at hx₂r ⊢; constructor <;> linarith
      have h1 := hAB _ hm
      have h2 : 0 < (x₂ - E) ^ 2 * (3 * A * ((E + 2 * x₂) / 3) + B) :=
        mul_pos (by positivity) (by linarith)
      have h3 : 0 < (x₂ - E) * d μ x₂ := by rw [e]; linarith
      exact pos_of_mul_pos_right h3 hlt.le

/-- **Local fold.** The statement of `local_fold_pos` for `α` of either sign. -/
private theorem local_fold {E r ε α β k : ℝ} (hk : 0 ≤ k) (hE0 : 0 < E) (hE1 : E < 1)
    (hα : α ≠ 0) (hr : 0 < r) (hrE : r ≤ E) (hrE1 : r ≤ 1 - E) (hβr : 6 * |β| * r ≤ |α|)
    (hε : 0 < ε) (hεk : 4 * (4 * k + 1) * ε ≤ |α|) (hεr : 16 * (1 + k) * ε ≤ |α| * r ^ 2)
    (p d : ℝ → ℝ → ℝ)
    (hp : ∀ μ x, p μ x = (x - E) ^ 2 * (α + β * (x - E)) + μ * (x * (1 - x) * (1 + k * x)))
    (hd : ∀ μ x, d μ x = 2 * (x - E) * (α + β * (x - E)) + β * (x - E) ^ 2 +
      μ * (-3 * k * x ^ 2 + 2 * (k - 1) * x + 1)) (μ : ℝ) (hμ : |μ| < ε) :
    (μ = 0 → ∀ x, |x - E| < r → (p μ x = 0 ↔ x = E)) ∧
    (0 < μ * α → ∀ x, |x - E| < r → p μ x ≠ 0) ∧
    (μ * α < 0 → ∃ x₁ x₂, x₁ < x₂ ∧ |x₁ - E| < r ∧ |x₂ - E| < r ∧ p μ x₁ = 0 ∧ p μ x₂ = 0 ∧
      (∀ x, |x - E| < r → p μ x = 0 → x = x₁ ∨ x = x₂) ∧ α * d μ x₁ < 0 ∧ 0 < α * d μ x₂) := by
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · rw [abs_of_neg hneg] at hβr hεk hεr
    have h := local_fold_pos hk hE0 hE1 (neg_pos.2 hneg) hr hrE hrE1 (by rwa [abs_neg])
      hε hεk hεr (fun μ x => -p (-μ) x) (fun μ x => -d (-μ) x)
      (fun μ x => by rw [hp]; ring) (fun μ x => by rw [hd]; ring) (-μ) (by rwa [abs_neg])
    simp only [neg_neg] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨fun h0 x hx => ?_, fun h0 x hx => ?_, fun h0 => ?_⟩
    · have := h1 (by rw [h0, neg_zero]) x hx
      rwa [neg_eq_zero] at this
    · have := h2 (by nlinarith) x hx
      intro hz; exact this (by rw [hz, neg_zero])
    · obtain ⟨x₁, x₂, h12, hx₁, hx₂, hz₁, hz₂, huniq, hd₁, hd₂⟩ := h3 (by nlinarith)
      refine ⟨x₁, x₂, h12, hx₁, hx₂, neg_eq_zero.1 hz₁, neg_eq_zero.1 hz₂,
        fun x hx hz => huniq x hx (by rw [hz, neg_zero]), ?_, ?_⟩
      · nlinarith
      · nlinarith
  · rw [abs_of_pos hpos] at hβr hεk hεr
    obtain ⟨h1, h2, h3⟩ := local_fold_pos hk hE0 hE1 hpos hr hrE hrE1 hβr hε hεk hεr p d hp hd μ hμ
    refine ⟨h1, fun h0 => h2 (pos_of_mul_pos_left h0 hpos.le), fun h0 => ?_⟩
    obtain ⟨x₁, x₂, h12, hx₁, hx₂, hz₁, hz₂, huniq, hd₁, hd₂⟩ :=
      h3 (neg_of_mul_neg_left h0 hpos.le)
    exact ⟨x₁, x₂, h12, hx₁, hx₂, hz₁, hz₂, huniq, mul_neg_of_pos_of_neg hpos hd₁,
      mul_pos hpos hd₂⟩

end Fold

/-! ### The saddle-node bifurcation -/

section SaddleNode

variable {a b c k m : ℝ}

-- The derivative of the cubic `P`.
private def cubicDeriv (a c k m x : ℝ) : ℝ :=
  -3 * k * m * x ^ 2 + 2 * (k * (a * c - 1 + m) - m) * x + (a * c - 1 + m + k)

private theorem hasDerivAt_cubic (a c k m x : ℝ) :
    HasDerivAt (cubic a c k m) (cubicDeriv a c k m x) x := by
  have : cubic a c k m = fun x => -(k * m) * x ^ 3 + (k * (a * c - 1 + m) - m) * x ^ 2 +
      (a * c - 1 + m + k) * x + (1 - c) := by
    funext x; unfold cubic; ring
  rw [this]
  refine (((((hasDerivAt_pow 3 x).const_mul (-(k * m))).fun_add
    ((hasDerivAt_pow 2 x).const_mul (k * (a * c - 1 + m) - m))).fun_add
    ((hasDerivAt_id' x).const_mul (a * c - 1 + m + k))).add_const (1 - c)).congr_deriv ?_
  unfold cubicDeriv; push_cast; ring

/-- The types at a positive equilibrium: a saddle where `P' > 0`, a stable node where `P' < 0`,
if `a (1 + k) < 1` and the off-diagonal entries of the Jacobian have a nonnegative product. -/
private theorem interior_types (hb : 0 < b) (hc : 0 < c) (hk : 0 ≤ k) (ha : 0 ≤ a)
    (hak : a * (1 + k) < 1) {x : ℝ} (hx : x ∈ Ioo 0 1) (hP : cubic a c k m x = 0)
    (hoff : 0 ≤ jacobian a b c k m x ((1 - x) / c) 0 1 * jacobian a b c k m x ((1 - x) / c) 1 0) :
    (0 < cubicDeriv a c k m x →
      linearType (jacobian a b c k m x ((1 - x) / c)).trace
        (jacobian a b c k m x ((1 - x) / c)).det = .saddle) ∧
    (cubicDeriv a c k m x < 0 →
      linearType (jacobian a b c k m x ((1 - x) / c)).trace
        (jacobian a b c k m x ((1 - x) / c)).det = .stableNode) := by
  obtain ⟨hdet, htr, -⟩ := jacobian_interior (b := b) hc hk hx.1 hP
  have hden : 0 < 1 + k * x := by have := hx.1; positivity
  have hy : 0 < (1 - x) / c := div_pos (by linarith [hx.2]) hc
  have hbxy : 0 < b * x * ((1 - x) / c) := by have := hx.1; positivity
  -- `a x < 1 / (1 + k x)`
  have hax : a * x < 1 / (1 + k * x) := by
    rw [lt_div_iff₀ hden]
    have h1 : x * (1 + k * x) ≤ 1 + k := by nlinarith [hx.1, hx.2]
    nlinarith [hx.1, hx.2]
  have htr' : (jacobian a b c k m x ((1 - x) / c)).trace < 0 := by
    rw [htr]; nlinarith [hx.1]
  unfold cubicDeriv
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · rw [linearType_eq_saddle_iff, hdet, neg_neg_iff_pos]
    exact div_pos (mul_pos hbxy hd) hden
  · rw [linearType_eq_stableNode_iff]
    refine ⟨?_, htr', ?_⟩
    · rw [hdet, neg_pos]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hbxy hd) hden
    · rw [Matrix.trace_fin_two, Matrix.det_fin_two]
      nlinarith [sq_nonneg (jacobian a b c k m x ((1 - x) / c) 0 0 -
        jacobian a b c k m x ((1 - x) / c) 1 1)]

-- `a x < 1 / (1 + k x)` for `0 < x < 1` when `a (1 + k) < 1`.
private theorem mul_lt_inv (hk : 0 ≤ k) (hak : a * (1 + k) < 1) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    a * x < 1 / (1 + k * x) := by
  have hden : 0 < 1 + k * x := by have := hx.1; positivity
  rw [lt_div_iff₀ hden]
  have h1 : x * (1 + k * x) ≤ 1 + k := by nlinarith [hx.1, hx.2]
  rcases le_or_gt a 0 with ha | ha
  · have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ha hx.1.le) hden.le
    linarith
  · nlinarith [hx.1, hx.2]

/-- **The saddle-node structure.** With `a = a₁` and `m` near `m_SN`, the positive equilibria
near `E₃ = (E, (1 - E) / c)` are: `E₃` alone at `m = m_SN`, where the Jacobian has determinant `0`
and negative trace; none on one side of `m_SN`; and a saddle and a stable node on the other side,
the side where `(m - m_SN) (c - c_E) > 0` with
`c_E = (E³ k³ + 3 E² k² + 3 E k + 1) / (3 E² k² + 3 E k + 1)`. -/
private theorem saddle_node {E : ℝ} (hb : 0 < b) (hE0 : 0 < E) (hE1 : E < 1) (hc : 0 < c)
    (hk : 0 < k) (hks : k < 1 / aSN c k E - 1)
    (hcne : c ≠ (E ^ 3 * k ^ 3 + 3 * E ^ 2 * k ^ 2 + 3 * E * k + 1) /
      (3 * E ^ 2 * k ^ 2 + 3 * E * k + 1)) :
    cubic (aSN c k E) c k (mSN c k E) E = 0 ∧ cubicDeriv (aSN c k E) c k (mSN c k E) E = 0 ∧
    field (aSN c k E) b c k (mSN c k E) ![E, (1 - E) / c] = 0 ∧
    (jacobian (aSN c k E) b c k (mSN c k E) E ((1 - E) / c)).det = 0 ∧
    (jacobian (aSN c k E) b c k (mSN c k E) E ((1 - E) / c)).trace < 0 ∧
    ∃ ε > 0, ∃ r > 0, ∀ m, |m - mSN c k E| < ε →
      (m = mSN c k E → {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1 ∧ field (aSN c k E) b c k m z = 0 ∧
        |z 0 - E| < r} = {![E, (1 - E) / c]}) ∧
      ((m - mSN c k E) * (c - (E ^ 3 * k ^ 3 + 3 * E ^ 2 * k ^ 2 + 3 * E * k + 1) /
          (3 * E ^ 2 * k ^ 2 + 3 * E * k + 1)) < 0 →
        {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1 ∧ field (aSN c k E) b c k m z = 0 ∧
          |z 0 - E| < r} = ∅) ∧
      (0 < (m - mSN c k E) * (c - (E ^ 3 * k ^ 3 + 3 * E ^ 2 * k ^ 2 + 3 * E * k + 1) /
          (3 * E ^ 2 * k ^ 2 + 3 * E * k + 1)) →
        ∃ z₁ z₂ : Fin 2 → ℝ, z₁ ≠ z₂ ∧
          {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1 ∧ field (aSN c k E) b c k m z = 0 ∧
            |z 0 - E| < r} = {z₁, z₂} ∧
          linearType (jacobian (aSN c k E) b c k m (z₁ 0) (z₁ 1)).trace
            (jacobian (aSN c k E) b c k m (z₁ 0) (z₁ 1)).det = .saddle ∧
          linearType (jacobian (aSN c k E) b c k m (z₂ 0) (z₂ 1)).trace
            (jacobian (aSN c k E) b c k m (z₂ 0) (z₂ 1)).det = .stableNode) := by
  set a := aSN c k E with ha_def
  set m₀ := mSN c k E with hm₀_def
  set cx := (E ^ 3 * k ^ 3 + 3 * E ^ 2 * k ^ 2 + 3 * E * k + 1) /
    (3 * E ^ 2 * k ^ 2 + 3 * E * k + 1) with hcx
  have hE : E ∈ Ioo (0 : ℝ) 1 := ⟨hE0, hE1⟩
  have hEk : 0 < 1 + E * k := by positivity
  have hEk2 : E ^ 2 * k ^ 2 + 2 * E * k + 1 ≠ 0 := by nlinarith
  -- `a > 0` and `a (1 + k) < 1`
  have ha0 : 0 < a := by
    by_contra h
    push Not at h
    have : 1 / a ≤ 0 := one_div_nonpos.2 h
    linarith
  have hak : a * (1 + k) < 1 := by
    have : 1 + k < 1 / a := by linarith
    rw [lt_div_iff₀ ha0] at this
    linarith
  -- `P(E) = P'(E) = 0` at `(a₁, m_SN)`
  have hPE : cubic a c k m₀ E = 0 := by
    simp only [cubic, ha_def, hm₀_def, aSN, mSN]
    field_simp
    ring
  have hdPE : cubicDeriv a c k m₀ E = 0 := by
    simp only [cubicDeriv, ha_def, hm₀_def, aSN, mSN]
    field_simp
    ring
  -- the second-order coefficient `α = P''(E) / 2` and the cubic coefficient `β`
  set β := -(k * m₀) with hβ
  set α := 3 * β * E + (k * (a * c - 1 + m₀) - m₀) with hα
  set κ := (3 * E ^ 2 * k ^ 2 + 3 * E * k + 1) / (E ^ 2 * (1 + E * k) ^ 2) with hκ
  have hκpos : 0 < κ := by positivity
  have hακ : α = -κ * (c - cx) := by
    simp only [hα, hβ, hκ, hcx, ha_def, hm₀_def, aSN, mSN]
    field_simp
    ring
  have hα0 : α ≠ 0 := by
    rw [hακ]
    exact mul_ne_zero (neg_ne_zero.2 hκpos.ne') (sub_ne_zero.2 hcne)
  set p : ℝ → ℝ → ℝ := fun μ x => cubic a c k (m₀ + μ) x with hp_def
  set d : ℝ → ℝ → ℝ := fun μ x => cubicDeriv a c k (m₀ + μ) x with hd_def
  have hp : ∀ μ x, p μ x = (x - E) ^ 2 * (α + β * (x - E)) +
      μ * (x * (1 - x) * (1 + k * x)) := fun μ x => by
    simp only [hp_def, hα, hβ]
    unfold cubic
    simp only [cubic, cubicDeriv] at hPE hdPE
    linear_combination hPE + (x - E) * hdPE
  have hd : ∀ μ x, d μ x = 2 * (x - E) * (α + β * (x - E)) + β * (x - E) ^ 2 +
      μ * (-3 * k * x ^ 2 + 2 * (k - 1) * x + 1) := fun μ x => by
    simp only [hd_def, hα, hβ]
    unfold cubicDeriv
    simp only [cubicDeriv] at hdPE
    linear_combination hdPE
  -- `1 + m_SN E > 0`, so the off-diagonal product is positive near `E`
  have hy : 0 < (1 - E) / c := div_pos (by linarith) hc
  have hax := mul_lt_inv hk.le hak hE
  have h1mE : 0 < 1 + m₀ * E := by
    have hbr := bracket_eq (a := a) (m := m₀) hc.ne' (show 1 + k * E ≠ 0 by positivity)
    rw [hPE, neg_zero, zero_div] at hbr
    have : (1 - E) / c * (1 + m₀ * E) = 1 / (1 + k * E) - a * E := by linarith
    have h2 : 0 < (1 - E) / c * (1 + m₀ * E) := by rw [this]; linarith
    exact pos_of_mul_pos_right h2 hy.le
  set g : ℝ → ℝ := fun x => c * (1 + 2 * k * x) - (1 - x) * (1 + k * x) ^ 2 with hg
  have hgE : 0 < g E := by
    have e : g E = E * (1 + E * k) ^ 2 * (1 + m₀ * E) := by
      simp only [hg, hm₀_def, mSN]
      field_simp
      ring
    rw [e]; positivity
  obtain ⟨rd, hrd, hrdg⟩ := Metric.eventually_nhds_iff.1
    ((show Continuous g by simp only [hg]; fun_prop).continuousAt.eventually (lt_mem_nhds hgE))
  -- the radius and the parameter window
  set r := min (min (E / 2) ((1 - E) / 2)) (min (|α| / (6 * |β| + 1)) rd) with hr_def
  have hαabs : 0 < |α| := abs_pos.2 hα0
  have hr : 0 < r := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (div_pos hαabs (by positivity)) hrd)
  have hrE : r ≤ E := (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
  have hrE1 : r ≤ 1 - E := (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))
  have hrd' : r ≤ rd := (min_le_right _ _).trans (min_le_right _ _)
  have hβr : 6 * |β| * r ≤ |α| := by
    have h1 : r ≤ |α| / (6 * |β| + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 6 * |β| * r ≤ 6 * |β| * (|α| / (6 * |β| + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 6 * |β| * (|α| / (6 * |β| + 1)) ≤ |α| := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg β]
    linarith
  set ε := min (|α| / (4 * (4 * k + 1))) (|α| * r ^ 2 / (16 * (1 + k))) with hε_def
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεk : 4 * (4 * k + 1) * ε ≤ |α| := by
    have := min_le_left (|α| / (4 * (4 * k + 1))) (|α| * r ^ 2 / (16 * (1 + k)))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hεr : 16 * (1 + k) * ε ≤ |α| * r ^ 2 := by
    have := min_le_right (|α| / (4 * (4 * k + 1))) (|α| * r ^ 2 / (16 * (1 + k)))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  -- the equilibrium `E₃` itself
  obtain ⟨hdet, htr, -⟩ := jacobian_interior (b := b) hc hk.le hE0 hPE
  have hE₃ := (pos_equilibrium_iff (a := a) (m := m₀) hb hc hk.le ![E, (1 - E) / c]).2
    ⟨by simpa using hE, by simp, by simpa using hPE⟩
  refine ⟨hPE, hdPE, hE₃.2.2, ?_, ?_, ε, hε, r, hr, fun m hm => ?_⟩
  · rw [hdet]; simp only [cubicDeriv] at hdPE; rw [hdPE]; simp
  · rw [htr]; have := mul_pos hb hE0; linarith
  -- membership in the local set of positive equilibria
  have hmem : ∀ z : Fin 2 → ℝ, (0 < z 0 ∧ 0 < z 1 ∧ field a b c k m z = 0 ∧ |z 0 - E| < r) ↔
      (|z 0 - E| < r ∧ z 1 = (1 - z 0) / c ∧ p (m - m₀) (z 0) = 0) := by
    intro z
    have hpm : p (m - m₀) (z 0) = cubic a c k m (z 0) := by
      simp only [hp_def]; congr 1; ring
    rw [hpm]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      obtain ⟨-, h4, h5⟩ := (pos_equilibrium_iff hb hc hk.le z).1 ⟨h0, h1, h2⟩
      exact ⟨h3, h4, h5⟩
    · rintro ⟨h3, h4, h5⟩
      have hz : z 0 ∈ Ioo (0 : ℝ) 1 := by
        rw [abs_lt] at h3; constructor <;> linarith
      obtain ⟨h0, h1, h2⟩ := (pos_equilibrium_iff hb hc hk.le z).2 ⟨hz, h4, h5⟩
      exact ⟨h0, h1, h2, h3⟩
  obtain ⟨h1, h2, h3⟩ := local_fold hk.le hE0 hE1 hα0 hr hrE hrE1 hβr hε hεk hεr p d hp hd
    (m - m₀) hm
  have hμα : (m - m₀) * α = -κ * ((m - m₀) * (c - cx)) := by rw [hακ]; ring
  refine ⟨fun hm0 => ?_, fun hneg => ?_, fun hpos => ?_⟩
  · ext z
    rw [Set.mem_ofPred_eq, hmem z, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, hz1, hz0⟩
      have hzE := (h1 (by rw [hm0, sub_self]) (z 0) hz).1 hz0
      rw [vec_eq z, hz1, hzE]
    · rintro rfl
      refine ⟨by simpa using hr, by simp, ?_⟩
      simp only [Matrix.cons_val_zero]
      exact (h1 (by rw [hm0, sub_self]) E (by simpa using hr)).2 rfl
  · ext z
    rw [Set.mem_ofPred_eq, hmem z]
    simp only [Set.mem_empty_iff_false, iff_false, not_and]
    intro hz _ hz0
    exact h2 (by rw [hμα]; exact mul_pos_of_neg_of_neg (neg_neg_of_pos hκpos) hneg) (z 0) hz hz0
  · obtain ⟨x₁, x₂, h12, hx₁, hx₂, hz₁, hz₂, huniq, hd₁, hd₂⟩ :=
      h3 (by rw [hμα]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hκpos) hpos)
    have hxI : ∀ x, |x - E| < r → x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
      rw [abs_lt] at hx; constructor <;> linarith
    have hcubic : ∀ x, p (m - m₀) x = cubic a c k m x := fun x => by
      simp only [hp_def]; congr 1; ring
    have hderiv : ∀ x, d (m - m₀) x = cubicDeriv a c k m x := fun x => by
      simp only [hd_def]; congr 1; ring
    -- the types at the two roots
    have htypes : ∀ x, |x - E| < r → p (m - m₀) x = 0 →
        (0 < d (m - m₀) x → linearType (jacobian a b c k m x ((1 - x) / c)).trace
          (jacobian a b c k m x ((1 - x) / c)).det = .saddle) ∧
        (d (m - m₀) x < 0 → linearType (jacobian a b c k m x ((1 - x) / c)).trace
          (jacobian a b c k m x ((1 - x) / c)).det = .stableNode) := by
      intro x hx hx0
      rw [hcubic] at hx0
      rw [hderiv]
      have hxI' := hxI x hx
      obtain ⟨-, -, hoff⟩ := jacobian_interior (b := b) hc hk.le hxI'.1 hx0
      have hgx : 0 < g x := hrdg (by rw [Real.dist_eq]; exact lt_of_lt_of_le hx hrd')
      have hden : 0 < 1 + k * x := by have := hxI'.1; positivity
      have hy' : 0 < (1 - x) / c := div_pos (by linarith [hxI'.2]) hc
      refine interior_types hb hc hk.le ha0.le hak hxI' hx0 ?_
      rw [hoff]
      have : (1 + 2 * k * x) / (1 + k * x) ^ 2 - (1 - x) / c = g x / (c * (1 + k * x) ^ 2) := by
        simp only [hg]; field_simp
      rw [this]
      positivity
    set X₁ : Fin 2 → ℝ := ![x₁, (1 - x₁) / c]
    set X₂ : Fin 2 → ℝ := ![x₂, (1 - x₂) / c]
    have hS : {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1 ∧ field a b c k m z = 0 ∧ |z 0 - E| < r} =
        {X₁, X₂} := by
      ext z
      rw [Set.mem_ofPred_eq, hmem z, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hz, hz1, hz0⟩
        rcases huniq (z 0) hz hz0 with h | h
        · left; rw [vec_eq z, hz1, h]
        · right; rw [vec_eq z, hz1, h]
      · rintro (rfl | rfl)
        · exact ⟨by simpa [X₁] using hx₁, by simp [X₁], by simpa [X₁] using hz₁⟩
        · exact ⟨by simpa [X₂] using hx₂, by simp [X₂], by simpa [X₂] using hz₂⟩
    have hne : X₁ ≠ X₂ := by
      intro h
      have := congrFun h 0
      simp [X₁, X₂] at this
      linarith
    rcases lt_or_gt_of_ne hα0 with hαn | hαp
    · -- `α < 0`: the saddle is at `x₁`, the node at `x₂`
      have hd₁' : 0 < d (m - m₀) x₁ := pos_of_mul_neg_right hd₁ hαn.le
      have hd₂' : d (m - m₀) x₂ < 0 := neg_of_mul_pos_right hd₂ hαn.le
      refine ⟨X₁, X₂, hne, hS, ?_, ?_⟩
      · simpa [X₁] using (htypes x₁ hx₁ hz₁).1 hd₁'
      · simpa [X₂] using (htypes x₂ hx₂ hz₂).2 hd₂'
    · -- `α > 0`: the node is at `x₁`, the saddle at `x₂`
      have hd₁' : d (m - m₀) x₁ < 0 := neg_of_mul_neg_right hd₁ hαp.le
      have hd₂' : 0 < d (m - m₀) x₂ := pos_of_mul_pos_right hd₂ hαp.le
      refine ⟨X₂, X₁, hne.symm, by rw [hS, Set.pair_comm], ?_, ?_⟩
      · simpa [X₂] using (htypes x₂ hx₂ hz₂).1 hd₂'
      · simpa [X₁] using (htypes x₁ hx₁ hz₁).2 hd₁'

/-- `(a₁, m_SN)` is the only pair `(a, m)` with `P(E) = P'(E) = 0`. -/
private theorem aSN_mSN_unique {E a' m' : ℝ} (hE0 : 0 < E) (hc : 0 < c) (hk : 0 ≤ k)
    (h₁ : cubic a' c k m' E = 0) (h₂ : cubicDeriv a' c k m' E = 0) :
    a' = aSN c k E ∧ m' = mSN c k E := by
  have hEk : 0 < 1 + k * E := by positivity
  have hEk2 : E ^ 2 * k ^ 2 + 2 * E * k + 1 ≠ 0 := by nlinarith
  have hPE : cubic (aSN c k E) c k (mSN c k E) E = 0 := by
    simp only [cubic, aSN, mSN]; field_simp; ring
  have hdPE : cubicDeriv (aSN c k E) c k (mSN c k E) E = 0 := by
    simp only [cubicDeriv, aSN, mSN]; field_simp; ring
  set da := a' - aSN c k E
  set dm := m' - mSN c k E
  unfold cubic at h₁ hPE
  unfold cubicDeriv at h₂ hdPE
  have e₁ : (1 + k * E) * (E * (c * da + (1 - E) * dm)) = 0 := by
    simp only [da, dm]; linear_combination h₁ - hPE
  have e₁' : c * da + (1 - E) * dm = 0 := by
    rcases mul_eq_zero.1 e₁ with h | h
    · exact absurd h hEk.ne'
    · exact (mul_eq_zero.1 h).resolve_left hE0.ne'
  have e₂ : (1 + k * E) * (c * da + (1 - 2 * E) * dm) = 0 := by
    simp only [da, dm] at e₁' ⊢; linear_combination h₂ - hdPE - k * E * e₁'
  have e₂' : c * da + (1 - 2 * E) * dm = 0 := (mul_eq_zero.1 e₂).resolve_left hEk.ne'
  have hdm : dm = 0 := by
    have : E * dm = 0 := by linear_combination e₁' - e₂'
    exact (mul_eq_zero.1 this).resolve_left hE0.ne'
  have hda : da = 0 := by
    rw [hdm, mul_zero, add_zero] at e₁'
    exact (mul_eq_zero.1 e₁').resolve_left hc.ne'
  exact ⟨sub_eq_zero.1 hda, sub_eq_zero.1 hdm⟩

end SaddleNode

/-! ### Spatially homogeneous solutions of the diffusive model -/

section Homogeneous

variable {a b c k m : ℝ} {γ : ℝ → Fin 2 → ℝ}

/-- A solution with positive initial values is `C¹` on `(0, ∞)`. -/
private theorem contDiffOn_solution (hk : 0 ≤ k) (h : IsSolution a b c k m γ)
    (hx0 : 0 < γ 0 0) : ContDiffOn ℝ 1 γ (Ioi 0) := by
  have hW : ∀ t ∈ Ioi (0 : ℝ), γ t ∈ {z : Fin 2 → ℝ | 0 < 1 + k * z 0} := fun t ht => by
    have := x_pos h hx0 t (le_of_lt ht)
    change 0 < 1 + k * γ t 0
    positivity
  have hderiv : EqOn (deriv γ) (fun t => field a b c k m (γ t)) (Ioi 0) := fun t ht =>
    (h t (le_of_lt ht)).deriv
  have hdiff : DifferentiableOn ℝ γ (Ioi 0) := fun t ht =>
    (h t (le_of_lt ht)).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn γ (Ioi 0) := hdiff.continuousOn
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨hdiff, by simp, ?_⟩
  refine (contDiffOn_congr hderiv).2 ?_
  exact contDiffOn_zero.2 ((contDiffOn_field a b c k m).continuousOn.comp hcont hW)

/-- **Spatially homogeneous solutions.** If `γ` solves the model with positive initial values,
then the spatially constant pair `(γ t 0, γ t 1)` is a classical solution of the diffusive model
on every open set, whose values converge in `L¹(Ω)` to the initial values as `t → 0⁺`. -/
private theorem homogeneous (hk : 0 ≤ k) (h : IsSolution a b c k m γ) (hx0 : 0 < γ 0 0) {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (d₁ d₂ : ℝ) :
    IsClassicalSolution Ω ρ d₁ d₂ a b c k m (fun t _ => γ t 0) (fun t _ => γ t 1) ∧
      Tendsto (fun t => ∫ _ in Ω, |γ t 0 - γ 0 0|) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => ∫ _ in Ω, |γ t 1 - γ 0 1|) (𝓝[>] 0) (𝓝 0) := by
  have hγ := contDiffOn_solution hk h hx0
  have hcoord : ∀ i : Fin 2, ContDiffOn ℝ 1
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => γ p.1 i) (Ioi 0 ×ˢ Ω) := fun i =>
    ((contDiffOn_pi.1 hγ i).comp contDiff_fst.contDiffOn fun p hp => hp.1)
  have hcont : ∀ i : Fin 2, Tendsto (fun t => ∫ _ in Ω, |γ t i - γ 0 i|) (𝓝[>] 0) (𝓝 0) := by
    intro i
    simp only [MeasureTheory.setIntegral_const, smul_eq_mul]
    have h0 : Tendsto (fun t => γ t i) (𝓝 0) (𝓝 (γ 0 i)) :=
      (hasDerivAt_pi.1 (h 0 le_rfl) i).continuousAt.tendsto
    have h1 : Tendsto (fun t => |γ t i - γ 0 i|) (𝓝 0) (𝓝 0) := by
      simpa using (h0.sub_const (γ 0 i)).abs
    simpa using (h1.const_mul (MeasureTheory.volume.real Ω)).mono_left nhdsWithin_le_nhds
  refine ⟨⟨hcoord 0, hcoord 1, fun t _ => ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const⟩, fun t ht x _ => ⟨?_, ?_⟩, fun t _ x _ => ⟨by simp, by simp⟩⟩,
    hcont 0, hcont 1⟩
  · simp only [InnerProductSpace.laplacian_const, Pi.zero_apply, mul_zero, zero_add]
    exact hasDerivAt_pi.1 (h t (le_of_lt ht)) 0
  · simp only [InnerProductSpace.laplacian_const, Pi.zero_apply, mul_zero, zero_add]
    exact hasDerivAt_pi.1 (h t (le_of_lt ht)) 1

end Homogeneous

/-! ### The theorem -/

/-- **Allelopathic phytoplankton model with fear: dynamics, stability and saddle-node.** Consider
`x' = b x (1 - x - c y)`, `y' = y (1 / (1 + k x) - y - a x - m x y)` (`field`, with `1 / 0` read as
`0`), forward solutions `γ` (`IsSolution`) with `x(t) = γ t 0`, `y(t) = γ t 1`, the matrices
`J x y = jacobian a b c k m x y`, the cubic `P = cubic a c k m` and `k* = 1 / a - 1`.

1. *Solutions.* Let `a, b, c, k, m > 0`. From every state `z₀` with `z₀ ≥ 0` a forward solution
   starts. Every forward solution with `x(0), y(0) > 0` has, for all `t ≥ 0`, `x(t) > 0`,
   `y(t) > 0`, `x(t) ≤ max (x(0), 1)` and `y(t) ≤ max (y(0), 1)`; and for every `ε > 0`, eventually
   `1 - c - ε ≤ x(t) ≤ 1 + ε` and `(1 / (1 + k) - a) / (1 + m) - ε ≤ y(t) ≤ 1 + ε`. If `k < k*` and
   `c < 1`, the system is permanent (`IsPermanent`).
2. *Boundary equilibria.* Let `a, b, c, k, m > 0`. A point `(x, y)` with `x = 0` or `y = 0` is an
   equilibrium iff it is `(0, 0)`, `(1, 0)` or `(0, 1)`. Wherever `1 + k x ≠ 0`, `field` has Fréchet
   derivative `J x y` at `(x, y)`. The complex eigenvalues of `J 0 0` are `b` and `1`, and its
   trace–determinant type (`linearType`) is `unstableNode`. Those of `J 1 0` are `-b` and
   `1 / (1 + k) - a`; its type is `stableNode` if `k > k*` and `saddle` if `k < k*`. Those of
   `J 0 1` are `b (1 - c)` and `-1`; its type is `stableNode` if `c > 1` and `saddle` if `c < 1`.
3. *Positive equilibria.* Let `a, b, c, k, m > 0`. A point `(x, y)` with `x, y > 0` is an
   equilibrium iff `0 < x < 1`, `y = (1 - x) / c` and `P(x) = 0`. If `c < 1` and `k < k*`, exactly
   one `x` with `0 < x < 1` has `P(x) = 0`.
4. *Periodic orbits and global stability.* Let `a, b, c, k, m > 0`. For the Dulac function
   `B = 1 / (x y)`, at every `x, y > 0` the partial derivatives `∂(B x')/∂x = -b / y` and
   `∂(B y')/∂y = -(1 + m x) / x` hold and their sum is negative. A forward solution with
   `x(0), y(0) > 0` that has some period `T > 0` on `[0, ∞)` is constant on `[0, ∞)`. If `c < 1`
   and `k < k*`, the root `x` of 3 gives a positive equilibrium `E₂* = (x, (1 - x) / c)` whose
   Jacobian has type `stableNode` and which is globally asymptotically stable on the open positive
   quadrant (`IsGloballyAsymptoticallyStableOn`).
5. *Saddle-node bifurcation.* Let `b, c > 0`, `0 < E < 1`, `k > 0`, `a₁ = aSN c k E`,
   `m_SN = mSN c k E`, `k < 1 / a₁ - 1` and
   `c ≠ c_E = (E³ k³ + 3 E² k² + 3 E k + 1) / (3 E² k² + 3 E k + 1)`.
   With `a = a₁` and `m = m_SN`, `P(E) = P'(E) = 0`, and `(a₁, m_SN)` is the only pair `(a, m)` of
   reals for which `P(E) = P'(E) = 0`. With `a = a₁` and `m = m_SN`, `E₃* = (E, (1 - E) / c)` is an
   equilibrium whose Jacobian has determinant `0` and negative trace. There are `ε, r > 0` such
   that, with `a = a₁`, for every real `m` with `|m - m_SN| < ε` the equilibria `(x, y)` with
   `x, y > 0` and `|x - E| < r` are: `E₃*` alone if `m = m_SN`; none if
   `(m - m_SN) (c - c_E) < 0`; and exactly two if `(m - m_SN) (c - c_E) > 0`, one of type `saddle`
   and one of type `stableNode`.
6. *Spatially homogeneous solutions of the diffusive model.* Let `k > 0`. If `γ` is a forward
   solution with `x(0) > 0` (any real `a, b, c, m`), then for every `n`, every set `Ω ⊆ ℝⁿ`, every
   `ρ : ℝⁿ → ℝ` and all real `d₁, d₂`, the pair `u(t, ·) = x(t)`, `v(t, ·) = y(t)` is a classical
   solution for `t > 0` of the diffusive model (`IsClassicalSolution`), and
   `∫_Ω |x(t) - x(0)| → 0` and `∫_Ω |y(t) - y(0)| → 0` as `t → 0⁺` (an integral over a set of
   infinite measure read as `0`).

Item 5 is stated for every real `m` near `m_SN`, which may be `≤ 0`, and for every `c > 0`; the
source's Theorem 10 is stated for its system (6), whose parameters are positive, under the further
hypotheses `c > 1` and `m_SN > m₁ = 1 - a₁ c - k`.

Source: S. Chen, F. Chen, V. Srivastava and R. D. Parshad, arXiv:2309.08383 (2023), version 1,
Theorems 1–7, 10 and 12. The source's own versions, where they differ: Theorem 2 states
boundedness as `lim sup x, y ≤ 1`; Theorem 3 states permanence with the constants `1` and
`min (1 - c, (1 / (1 + k) - a) / (1 + m))`; Theorem 6 states that there is no limit cycle in
the open positive quadrant, by the Bendixson–Dulac criterion with `B = 1 / (x y)`; Theorem 10 states
the saddle-node bifurcation through Sotomayor's conditions; and Theorem 12 states that for constant
initial data `c, d > 0` the dynamics of the diffusive system and of its kinetic system are
equivalent. -/
theorem dynamics_stability_saddleNode :
    (∀ a b c k m : ℝ, 0 < a → 0 < b → 0 < c → 0 < k → 0 < m →
      (∀ z₀ : Fin 2 → ℝ, 0 ≤ z₀ → ∃ γ, IsSolution a b c k m γ ∧ γ 0 = z₀) ∧
      (∀ γ, IsSolution a b c k m γ → 0 < γ 0 0 → 0 < γ 0 1 →
        (∀ t, 0 ≤ t → 0 < γ t 0 ∧ 0 < γ t 1 ∧ γ t 0 ≤ max (γ 0 0) 1 ∧
          γ t 1 ≤ max (γ 0 1) 1) ∧
        ∀ ε > 0, ∀ᶠ t in atTop, 1 - c - ε ≤ γ t 0 ∧ γ t 0 ≤ 1 + ε ∧
          (1 / (1 + k) - a) / (1 + m) - ε ≤ γ t 1 ∧ γ t 1 ≤ 1 + ε) ∧
      (k < 1 / a - 1 → c < 1 → IsPermanent a b c k m)) ∧
    (∀ a b c k m : ℝ, 0 < a → 0 < b → 0 < c → 0 < k → 0 < m →
      (∀ x y, (x = 0 ∨ y = 0) → (field a b c k m ![x, y] = 0 ↔
        (x, y) = (0, 0) ∨ (x, y) = (1, 0) ∨ (x, y) = (0, 1))) ∧
      (∀ x y, 1 + k * x ≠ 0 → HasFDerivAt (field a b c k m)
        (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian a b c k m x y))) ![x, y]) ∧
      (∀ z : ℂ, z ∈ spectrum ℂ ((jacobian a b c k m 0 0).map (algebraMap ℝ ℂ)) ↔
        z = (b : ℂ) ∨ z = 1) ∧
      linearType (jacobian a b c k m 0 0).trace (jacobian a b c k m 0 0).det = .unstableNode ∧
      (∀ z : ℂ, z ∈ spectrum ℂ ((jacobian a b c k m 1 0).map (algebraMap ℝ ℂ)) ↔
        z = ((-b : ℝ) : ℂ) ∨ z = ((1 / (1 + k) - a : ℝ) : ℂ)) ∧
      (1 / a - 1 < k →
        linearType (jacobian a b c k m 1 0).trace (jacobian a b c k m 1 0).det = .stableNode) ∧
      (k < 1 / a - 1 →
        linearType (jacobian a b c k m 1 0).trace (jacobian a b c k m 1 0).det = .saddle) ∧
      (∀ z : ℂ, z ∈ spectrum ℂ ((jacobian a b c k m 0 1).map (algebraMap ℝ ℂ)) ↔
        z = ((b * (1 - c) : ℝ) : ℂ) ∨ z = -1) ∧
      (1 < c →
        linearType (jacobian a b c k m 0 1).trace (jacobian a b c k m 0 1).det = .stableNode) ∧
      (c < 1 →
        linearType (jacobian a b c k m 0 1).trace (jacobian a b c k m 0 1).det = .saddle)) ∧
    (∀ a b c k m : ℝ, 0 < a → 0 < b → 0 < c → 0 < k → 0 < m →
      (∀ z : Fin 2 → ℝ, (0 < z 0 ∧ 0 < z 1 ∧ field a b c k m z = 0) ↔
        (z 0 ∈ Ioo 0 1 ∧ z 1 = (1 - z 0) / c ∧ cubic a c k m (z 0) = 0)) ∧
      (c < 1 → k < 1 / a - 1 → ∃! x, x ∈ Ioo 0 1 ∧ cubic a c k m x = 0)) ∧
    (∀ a b c k m : ℝ, 0 < a → 0 < b → 0 < c → 0 < k → 0 < m →
      (∀ x y, 0 < x → 0 < y →
        HasDerivAt (fun s => b * s * (1 - s - c * y) / (s * y)) (-(b / y)) x ∧
        HasDerivAt (fun s => s * (1 / (1 + k * x) - s - a * x - m * x * s) / (x * s))
          (-((1 + m * x) / x)) y ∧
        -(b / y) - (1 + m * x) / x < 0) ∧
      (∀ γ, IsSolution a b c k m γ → 0 < γ 0 0 → 0 < γ 0 1 → ∀ T > 0,
        (∀ t, 0 ≤ t → γ (t + T) = γ t) → ∀ t, 0 ≤ t → γ t = γ 0) ∧
      (c < 1 → k < 1 / a - 1 → ∃ x ∈ Ioo 0 1, cubic a c k m x = 0 ∧
        linearType (jacobian a b c k m x ((1 - x) / c)).trace
          (jacobian a b c k m x ((1 - x) / c)).det = .stableNode ∧
        IsGloballyAsymptoticallyStableOn a b c k m {z | 0 < z 0 ∧ 0 < z 1}
          ![x, (1 - x) / c])) ∧
    (∀ b c k E : ℝ, 0 < b → 0 < c → 0 < E → E < 1 → 0 < k → k < 1 / aSN c k E - 1 →
      c ≠ (E ^ 3 * k ^ 3 + 3 * E ^ 2 * k ^ 2 + 3 * E * k + 1) /
        (3 * E ^ 2 * k ^ 2 + 3 * E * k + 1) →
      cubic (aSN c k E) c k (mSN c k E) E = 0 ∧
      deriv (cubic (aSN c k E) c k (mSN c k E)) E = 0 ∧
      (∀ a' m', cubic a' c k m' E = 0 → deriv (cubic a' c k m') E = 0 →
        a' = aSN c k E ∧ m' = mSN c k E) ∧
      field (aSN c k E) b c k (mSN c k E) ![E, (1 - E) / c] = 0 ∧
      (jacobian (aSN c k E) b c k (mSN c k E) E ((1 - E) / c)).det = 0 ∧
      (jacobian (aSN c k E) b c k (mSN c k E) E ((1 - E) / c)).trace < 0 ∧
      ∃ ε > 0, ∃ r > 0, ∀ m, |m - mSN c k E| < ε →
        (m = mSN c k E → {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1 ∧
          field (aSN c k E) b c k m z = 0 ∧ |z 0 - E| < r} = {![E, (1 - E) / c]}) ∧
        ((m - mSN c k E) * (c - (E ^ 3 * k ^ 3 + 3 * E ^ 2 * k ^ 2 + 3 * E * k + 1) /
            (3 * E ^ 2 * k ^ 2 + 3 * E * k + 1)) < 0 →
          {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1 ∧ field (aSN c k E) b c k m z = 0 ∧
            |z 0 - E| < r} = ∅) ∧
        (0 < (m - mSN c k E) * (c - (E ^ 3 * k ^ 3 + 3 * E ^ 2 * k ^ 2 + 3 * E * k + 1) /
            (3 * E ^ 2 * k ^ 2 + 3 * E * k + 1)) →
          ∃ z₁ z₂ : Fin 2 → ℝ, z₁ ≠ z₂ ∧
            {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1 ∧ field (aSN c k E) b c k m z = 0 ∧
              |z 0 - E| < r} = {z₁, z₂} ∧
            linearType (jacobian (aSN c k E) b c k m (z₁ 0) (z₁ 1)).trace
              (jacobian (aSN c k E) b c k m (z₁ 0) (z₁ 1)).det = .saddle ∧
            linearType (jacobian (aSN c k E) b c k m (z₂ 0) (z₂ 1)).trace
              (jacobian (aSN c k E) b c k m (z₂ 0) (z₂ 1)).det = .stableNode)) ∧
    (∀ a b c k m : ℝ, 0 < k → ∀ γ, IsSolution a b c k m γ → 0 < γ 0 0 →
      ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
        (d₁ d₂ : ℝ),
        IsClassicalSolution Ω ρ d₁ d₂ a b c k m (fun t _ => γ t 0) (fun t _ => γ t 1) ∧
        Tendsto (fun t => ∫ _ in Ω, |γ t 0 - γ 0 0|) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun t => ∫ _ in Ω, |γ t 1 - γ 0 1|) (𝓝[>] 0) (𝓝 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun a b c k m hk γ h hx0 n Ω ρ d₁ d₂ =>
    homogeneous hk.le h hx0 ρ d₁ d₂⟩
  · -- solutions: existence, positivity, bounds, permanence
    intro a b c k m ha hb hc hk hm
    have hsol : ∀ γ, IsSolution a b c k m γ → 0 < γ 0 0 → 0 < γ 0 1 →
        ∀ ε > 0, ∀ᶠ t in atTop, 1 - c - ε ≤ γ t 0 ∧ γ t 0 ≤ 1 + ε ∧
          (1 / (1 + k) - a) / (1 + m) - ε ≤ γ t 1 ∧ γ t 1 ≤ 1 + ε := by
      intro γ h hx0 hy0 ε hε
      filter_upwards [eventually_x_ge hb hc ha.le hk.le hm.le h hx0 hy0 hε,
        eventually_y_ge hb hc ha.le hk.le hm.le h hx0 hy0 hε,
        eventually_le_one_add hb hc ha.le hk.le hm.le h hx0 hy0 hε] with t h1 h2 h3
      exact ⟨h1, h3.1, h2, h3.2⟩
    refine ⟨fun z₀ hz₀ => exists_solution ha.le hb.le hc.le hk.le hm.le hz₀,
      fun γ h hx0 hy0 => ⟨fun t ht => ⟨x_pos h hx0 t ht, y_pos hk.le h hx0 hy0 t ht,
        x_le_max hb hc hk.le h hx0 hy0 t ht, y_le_max ha.le hk.le hm.le h hx0 hy0 t ht⟩,
        hsol γ h hx0 hy0⟩, fun hks hc1 => ?_⟩
    have hak : a < 1 / (1 + k) := by
      rw [lt_div_iff₀ (by positivity)]
      have : 1 + k < 1 / a := by linarith
      rw [lt_div_iff₀ ha] at this; linarith
    refine ⟨min (1 - c) ((1 / (1 + k) - a) / (1 + m)), 1,
      lt_min (by linarith) (div_pos (by linarith) (by linarith)), one_pos,
      fun γ h hx0 hy0 ε hε => ?_⟩
    filter_upwards [hsol γ h hx0 hy0 ε hε] with t ht
    refine Fin.forall_fin_two.2 ⟨⟨?_, ht.2.1⟩, ⟨?_, ht.2.2.2⟩⟩
    · linarith [min_le_left (1 - c) ((1 / (1 + k) - a) / (1 + m)), ht.1]
    · linarith [min_le_right (1 - c) ((1 / (1 + k) - a) / (1 + m)), ht.2.2.1]
  · -- boundary equilibria and their linearizations
    intro a b c k m ha hb hc hk hm
    have hT₀ := linearType_triangular (M := jacobian a b c k m 0 0)
      (by rw [jacobian_E₀]; simp)
    have hT₁ := linearType_triangular (M := jacobian a b c k m 1 0)
      (by rw [jacobian_E₁]; simp)
    have hT₂ := linearType_triangular (M := jacobian a b c k m 0 1)
      (by rw [jacobian_E₂]; simp)
    rw [jacobian_E₀] at hT₀
    rw [jacobian_E₁] at hT₁
    rw [jacobian_E₂] at hT₂
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at hT₀ hT₁ hT₂
    have hk1 : 0 < 1 + k := by linarith
    refine ⟨fun x y h => boundary_equilibrium_iff hb h,
      fun x y hd => hasFDerivAt_field a b c k m x y hd,
      fun z => ?_, ?_, fun z => ?_, fun h => ?_, fun h => ?_, fun z => ?_, fun h => ?_,
      fun h => ?_⟩
    · rw [mem_spectrum_triangular (by rw [jacobian_E₀]; simp), jacobian_E₀]; simp
    · rw [jacobian_E₀]; exact hT₀.2.1 hb one_pos
    · rw [mem_spectrum_triangular (by rw [jacobian_E₁]; simp), jacobian_E₁]; simp
    · rw [jacobian_E₁]
      refine hT₁.1 (by linarith) ?_
      have : 1 / a < 1 + k := by linarith
      rw [div_lt_iff₀ ha] at this
      rw [sub_neg, div_lt_iff₀ hk1]; linarith
    · rw [jacobian_E₁]
      refine hT₁.2.2 (mul_neg_of_neg_of_pos (by linarith) ?_)
      have : 1 + k < 1 / a := by linarith
      rw [lt_div_iff₀ ha] at this
      rw [sub_pos, lt_div_iff₀ hk1]; linarith
    · rw [mem_spectrum_triangular (by rw [jacobian_E₂]; simp), jacobian_E₂]; simp
    · rw [jacobian_E₂]
      exact hT₂.1 (mul_neg_of_pos_of_neg hb (by linarith)) (by norm_num)
    · rw [jacobian_E₂]
      exact hT₂.2.2 (mul_neg_of_pos_of_neg (mul_pos hb (by linarith)) (by norm_num))
  · -- positive equilibria
    intro a b c k m ha hb hc hk hm
    exact ⟨pos_equilibrium_iff hb hc hk.le, fun hc1 hks => cubic_existsUnique ha hc hc1 hk hm hks⟩
  · -- no periodic orbits; the Dulac function; global stability
    intro a b c k m ha hb hc hk hm
    refine ⟨fun x y hx hy => dulac hb hm.le hx hy,
      fun γ h hx0 hy0 T hT hper => eq_of_periodic ha.le hb hc hk.le hm.le h hx0 hy0 hT hper,
      fun hc1 hks => ?_⟩
    obtain ⟨xs, ⟨hxs, hP⟩, -⟩ := cubic_existsUnique ha hc hc1 hk hm hks
    have hak : a * (1 + k) < 1 := by
      have : 1 + k < 1 / a := by linarith
      rw [lt_div_iff₀ ha] at this; linarith
    have hoff : 0 ≤ jacobian a b c k m xs ((1 - xs) / c) 0 1 *
        jacobian a b c k m xs ((1 - xs) / c) 1 0 := by
      have hy : 0 < (1 - xs) / c := div_pos (by linarith [hxs.2]) hc
      have h1 : 0 < b * c * xs := by have := hxs.1; positivity
      have h2 : 0 < (1 - xs) / c * (k / (1 + k * xs) ^ 2 + a + m * ((1 - xs) / c)) := by
        have := hxs.1; positivity
      simp only [jacobian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      nlinarith
    have hnode := (interior_types hb hc hk.le ha.le hak hxs hP hoff).2
      (cubicDeriv_neg hc1 hk hm hxs.1 hP)
    refine ⟨xs, hxs, hP, hnode, ?_,
      fun γ h hγ => tendsto_E₂ ha hb hc hc1 hk hm hks hxs hP h hγ.1 hγ.2⟩
    obtain ⟨hΔ, hτ, -⟩ := linearType_eq_stableNode_iff.1 hnode
    have hE := (pos_equilibrium_iff (a := a) (m := m) hb hc hk.le ![xs, (1 - xs) / c]).2
      ⟨by simpa using hxs, by simp, by simpa using hP⟩
    exact isLyapunovStable_of_isHurwitz (by have := hxs.1; positivity) hE.2.2
      ((isHurwitz_iff_trace_neg_and_det_pos _).2 ⟨hτ, hΔ⟩)
  · -- the saddle-node bifurcation
    intro b c k E hb hc hE0 hE1 hk hks hcne
    obtain ⟨hPE, hdPE, hfield, hdet, htr, hfold⟩ := saddle_node hb hE0 hE1 hc hk hks hcne
    refine ⟨hPE, by rw [(hasDerivAt_cubic _ _ _ _ E).deriv]; exact hdPE,
      fun a' m' h₁ h₂ => aSN_mSN_unique hE0 hc hk.le h₁
        (by rwa [(hasDerivAt_cubic _ _ _ _ E).deriv] at h₂), hfield, hdet, htr, hfold⟩

end Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear
