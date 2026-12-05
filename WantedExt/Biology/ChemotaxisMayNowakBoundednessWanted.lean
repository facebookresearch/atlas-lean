/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Closure
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

namespace WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted

open Laplacian MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace

/-- Partial derivative in the `i`-th coordinate direction: `D (φ) x (e i)` where
`e i` is the `i`-th standard basis vector. At points of nondifferentiability its
value is `0`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))

/-- Test functions on `U`: smooth compactly supported functions with support in `U`. -/
def IsTestFunctionOn {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-- Weak partial derivative on `U`: `g = ∂ᵢ u` when
`∫ u ∂ᵢφ = -∫ g φ` for every test function `φ`. Integrals are `0` when the
integrand is not integrable. -/
def IsWeakPartialDerivOn {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (i : Fin n)
    (u g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, IsTestFunctionOn U φ →
    ∫ x in U, u x * partialDeriv i φ x = -∫ x in U, g x * φ x

/-- Membership in `W^{1,∞}(Ω)`: `v ∈ L^∞(Ω)` with every first weak partial
derivative in `L^∞(Ω)`. -/
def MemW1InftyOn {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemLp v ∞ (volume.restrict Ω) ∧
    ∀ i : Fin n, ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      MemLp g ∞ (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i v g

/-- Signed distance to the boundary of `Ω`: distance to the complement minus
distance to `Ω`. It is positive inside `Ω`, negative outside, and zero on `∂Ω`.
For a smooth bounded domain it is smooth near the boundary with unit gradient
equal to the inward unit normal on `∂Ω`. -/
noncomputable def signedDist {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Metric.infDist y Ωᶜ - Metric.infDist y Ω

/-- Smooth bounded domain in `ℝⁿ`: nonempty connected open bounded set whose
signed distance is `C^∞` on an open neighbourhood of the boundary, with unit
gradient at every boundary point. The boundary is then `{d = 0}` with
nonvanishing gradient. -/
def IsSmoothBoundedDomain {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ frontier Ω ⊆ U ∧
      ContDiffOn ℝ ∞ (signedDist Ω) U ∧
      ∀ x ∈ frontier Ω, ‖gradient (signedDist Ω) x‖ = 1

/-- First spatial partial derivative within `closure Ω`: the `i`-th component of
`fderivWithin` on `closure Ω`. On the open set `Ω` it agrees with `partialDeriv`
for differentiable slices; at boundary points it is the one-sided derivative.
Its value is `0` in direction `e i` when not differentiable within. -/
noncomputable def gradWithin {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  (fderivWithin ℝ (fun y => u (y, t)) (closure Ω) x)
    (EuclideanSpace.single i (1 : ℝ))

/-- Second spatial partial derivatives within `closure Ω`: the `j`-th component
of `fderivWithin` of `gradWithin Ω u t · i` on `closure Ω`. -/
noncomputable def hessWithin {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℝ :=
  (fderivWithin ℝ (fun y => gradWithin Ω u t y i) (closure Ω) x)
    (EuclideanSpace.single j (1 : ℝ))

/-- Time derivative of the time slice at `x`: `∂ₜu(x,t)`. Its value is `0`
when the slice is not differentiable at `t`. -/
noncomputable def timeDeriv {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  deriv (fun s => u (x, s)) t

/-- Classical solution of the chemotaxis May-Nowak system (P) with homogeneous
Neumann boundary conditions and initial data `u0, v0, w0`: continuous on
`closure Ω × [0,∞)`; `C^2` in space on `Ω` and on `closure Ω` for each `t > 0`;
`C^1` in time on `(0,∞)` for each `x ∈ closure Ω`; jointly `C^{2,1}` up to the
spatial boundary for `t > 0` (first and second spatial within-derivatives and
time derivatives are jointly continuous on `closure Ω × (0,∞)`); `v` satisfies
the source's time continuity into `W^{1,q}(Ω)` for `q > n` via the stand-in
that its spatial within-gradients are Cauchy in `L^q(Ω)` as `t → 0+`
(`L^q` continuity at positive times follows from joint continuity);
satisfying the three equations pointwise on `Ω × (0,∞)`; zero normal derivative
on `∂Ω × (0,∞)` via `fderivWithin` on `closure Ω` paired with the inward
signed-distance gradient; and the initial conditions on `closure Ω`.
The chemotaxis term `∇·(u∇v)` is written in product-rule form
`⟨∇u,∇v⟩ + u Δv`, which agrees with the divergence form for `C^2` functions. -/
def IsClassicalSolution {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : ℝ → ℝ) (κ : ℝ)
    (u0 v0 w0 : EuclideanSpace ℝ (Fin n) → ℝ)
    (u v w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  ContinuousOn u (closure Ω ×ˢ Set.Ici 0) ∧
  ContinuousOn v (closure Ω ×ˢ Set.Ici 0) ∧
  ContinuousOn w (closure Ω ×ˢ Set.Ici 0) ∧
  (∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y => u (y, t)) Ω) ∧
  (∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y => v (y, t)) Ω) ∧
  (∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y => w (y, t)) Ω) ∧
  (∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y => u (y, t)) (closure Ω)) ∧
  (∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y => v (y, t)) (closure Ω)) ∧
  (∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y => w (y, t)) (closure Ω)) ∧
  (∀ x ∈ closure Ω, ContDiffOn ℝ 1 (fun s => u (x, s)) (Set.Ioi 0)) ∧
  (∀ x ∈ closure Ω, ContDiffOn ℝ 1 (fun s => v (x, s)) (Set.Ioi 0)) ∧
  (∀ x ∈ closure Ω, ContDiffOn ℝ 1 (fun s => w (x, s)) (Set.Ioi 0)) ∧
  (∀ i : Fin n, ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin n) × ℝ => gradWithin Ω u p.2 p.1 i)
    (closure Ω ×ˢ Set.Ioi 0)) ∧
  (∀ i : Fin n, ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin n) × ℝ => gradWithin Ω v p.2 p.1 i)
    (closure Ω ×ˢ Set.Ioi 0)) ∧
  (∀ i : Fin n, ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin n) × ℝ => gradWithin Ω w p.2 p.1 i)
    (closure Ω ×ˢ Set.Ioi 0)) ∧
  (∀ i j : Fin n, ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin n) × ℝ => hessWithin Ω u p.2 p.1 i j)
    (closure Ω ×ˢ Set.Ioi 0)) ∧
  (∀ i j : Fin n, ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin n) × ℝ => hessWithin Ω v p.2 p.1 i j)
    (closure Ω ×ˢ Set.Ioi 0)) ∧
  (∀ i j : Fin n, ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin n) × ℝ => hessWithin Ω w p.2 p.1 i j)
    (closure Ω ×ˢ Set.Ioi 0)) ∧
  ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => timeDeriv u p.1 p.2)
    (closure Ω ×ˢ Set.Ioi 0) ∧
  ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => timeDeriv v p.1 p.2)
    (closure Ω ×ˢ Set.Ioi 0) ∧
  ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => timeDeriv w p.1 p.2)
    (closure Ω ×ˢ Set.Ioi 0) ∧
  (∀ q : ℝ, (n : ℝ) < q → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < δ → 0 < t₂ → t₂ < δ →
      ∀ i : Fin n, eLpNorm
        (fun x => gradWithin Ω v t₁ x i - gradWithin Ω v t₂ x i)
        (ENNReal.ofReal q) (volume.restrict Ω) < ENNReal.ofReal ε) ∧
  (∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
    deriv (fun s => u (x, s)) t =
      Δ (fun y => u (y, t)) x -
        (⟪gradient (fun y => u (y, t)) x, gradient (fun y => v (y, t)) x⟫_ℝ +
          u (x, t) * Δ (fun y => v (y, t)) x) -
        u (x, t) - f (u (x, t)) * w (x, t) + κ) ∧
  (∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
    deriv (fun s => v (x, s)) t =
      Δ (fun y => v (y, t)) x - v (x, t) + f (u (x, t)) * w (x, t)) ∧
  (∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
    deriv (fun s => w (x, s)) t =
      Δ (fun y => w (y, t)) x - w (x, t) + v (x, t)) ∧
  (∀ x ∈ frontier Ω, ∀ t : ℝ, 0 < t →
    (fderivWithin ℝ (fun y => u (y, t)) (closure Ω) x)
      (gradient (signedDist Ω) x) = 0) ∧
  (∀ x ∈ frontier Ω, ∀ t : ℝ, 0 < t →
    (fderivWithin ℝ (fun y => v (y, t)) (closure Ω) x)
      (gradient (signedDist Ω) x) = 0) ∧
  (∀ x ∈ frontier Ω, ∀ t : ℝ, 0 < t →
    (fderivWithin ℝ (fun y => w (y, t)) (closure Ω) x)
      (gradient (signedDist Ω) x) = 0) ∧
  ∀ x ∈ closure Ω, u (x, 0) = u0 x ∧ v (x, 0) = v0 x ∧ w (x, 0) = w0 x

/-- Nonnegativity on `closure Ω × [0,∞)`. -/
def IsNonnegativeSolution {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u v w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  ∀ x ∈ closure Ω, ∀ t ∈ Set.Ici (0 : ℝ),
    0 ≤ u (x, t) ∧ 0 ≤ v (x, t) ∧ 0 ≤ w (x, t)

/-- Uniform-in-time boundedness: there is `C > 0` with
`‖u(·,t)‖_{L^∞} + ‖v(·,t)‖_{W^{1,∞}} + ‖w(·,t)‖_{L^∞} < C` for all `t > 0`,
where the `W^{1,∞}` norm uses the classical spatial derivatives (which agree
with the weak derivatives for classical solutions). Norms are `eLpNorm`
with `∞` on `Ω`; the bound `< ofReal C` forces each to be finite. -/
def IsBoundedSolution {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u v w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
    eLpNorm (fun y => u (y, t)) ∞ (volume.restrict Ω) +
      (eLpNorm (fun y => v (y, t)) ∞ (volume.restrict Ω) +
        ∑ i, eLpNorm (partialDeriv i (fun y => v (y, t))) ∞
          (volume.restrict Ω)) +
      eLpNorm (fun y => w (y, t)) ∞ (volume.restrict Ω) < ENNReal.ofReal C

/-- **Global boundedness of the chemotaxis May-Nowak model under mildly
saturated conversion.** Let `Ω ⊂ ℝⁿ` be a smooth bounded domain (`n ≥ 1`),
`κ ≥ 0`, and `f ∈ C^1([0,∞))` with `f ≥ 0`, `f(0) = 0` and
`f(s) ≤ K_f s^α` for all `s ≥ 1` for some `K_f > 0` and `α ∈ ℝ`. If
`α < 2/n` then for all nonnegative `u0 ∈ C^0(closure Ω)`,
`v0 ∈ W^{1,∞}(Ω)`, `w0 ∈ C^0(closure Ω)` the system
`u_t = Δu - ∇·(u∇v) - u - f(u)w + κ`,
`v_t = Δv - v + f(u)w`, `w_t = Δw - w + v` on `Ω × (0,∞)` with homogeneous
Neumann boundary conditions has a unique nonnegative global classical solution,
and it is bounded uniformly in time. In particular in one dimension even
superlinear `f(s) = s^α` with `α < 2` cannot blow up.

Smoothness is encoded by `C^∞` signed distance on a neighbourhood of `∂Ω` with
unit gradient (the inward normal); the Neumann condition is vanishing
`fderivWithin` on `closure Ω` paired with that gradient; `n ≥ 1` is supplied
since `2/n` needs it. The `W^{1,∞}` initial regularity uses weak derivatives;
the `W^{1,∞}` norm in the bound uses classical derivatives. Following the
source, `v0` is the continuous representative on `closure Ω` (hence
`ContinuousOn` and nonnegativity there). Classical solutions are jointly
`C^{2,1}` up to the boundary with `v ∈ C^0([0,∞); W^{1,q})` for `q > n`
(via Cauchy gradients at `t = 0`); uniqueness is equality on
`closure Ω × [0,∞)` (`Set.EqOn`).

Source: M. Fuest, "Boundedness enforced by mildly saturated conversion in a
chemotaxis-May-Nowak model for virus infection", arXiv (2018), system (P) and
Theorem 1.1 in Section 1, https://doi.org/10.48550/arXiv.1809.10960.
Published version: J. Math. Anal. Appl. 472(2) (2019), 1729-1740,
https://doi.org/10.1016/j.jmaa.2018.12.020. -/
public theorem_wanted exists_unique_globalBounded_of_subcritical {n : ℕ}
    (hn : 1 ≤ n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsSmoothBoundedDomain Ω) (f : ℝ → ℝ) (κ α : ℝ) (hκ : 0 ≤ κ)
    (hf_C1 : ContDiffOn ℝ 1 f (Set.Ici 0))
    (hf_nonneg : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ f s) (hf_zero : f 0 = 0)
    (Kf : ℝ) (hKf : 0 < Kf)
    (hf_growth : ∀ s : ℝ, 1 ≤ s → f s ≤ Kf * s ^ α)
    (hα : α < 2 / (n : ℝ))
    (u0 v0 w0 : EuclideanSpace ℝ (Fin n) → ℝ)
    (hu0_cont : ContinuousOn u0 (closure Ω))
    (hu0_nonneg : ∀ x ∈ closure Ω, 0 ≤ u0 x)
    (hv0_mem : MemW1InftyOn Ω v0)
    (hv0_cont : ContinuousOn v0 (closure Ω))
    (hv0_nonneg : ∀ x ∈ closure Ω, 0 ≤ v0 x)
    (hw0_cont : ContinuousOn w0 (closure Ω))
    (hw0_nonneg : ∀ x ∈ closure Ω, 0 ≤ w0 x) :
    ∃ u v w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      IsClassicalSolution Ω f κ u0 v0 w0 u v w ∧
      IsNonnegativeSolution Ω u v w ∧
      IsBoundedSolution Ω u v w ∧
      ∀ u' v' w' : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
        IsClassicalSolution Ω f κ u0 v0 w0 u' v' w' →
        IsNonnegativeSolution Ω u' v' w' →
          Set.EqOn u' u (closure Ω ×ˢ Set.Ici 0) ∧
          Set.EqOn v' v (closure Ω ×ˢ Set.Ici 0) ∧
          Set.EqOn w' w (closure Ω ×ˢ Set.Ici 0)

end WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
