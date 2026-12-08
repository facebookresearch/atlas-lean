/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.StableUnstableManifolds
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

@[expose] public section

namespace MathlibExt.Dynamics.PlanarHopfNormalFormWanted

open scoped Topology ContDiff
open MathlibExt.Dynamics.StableUnstableManifoldsWanted.Dynamics.StableUnstableManifoldsProblem

/-- The real Wirtinger derivative `∂/∂z = (∂/∂x - i ∂/∂y)/2`. -/
noncomputable def wirtingerZ (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ G z 1 - Complex.I * fderiv ℝ G z Complex.I) / 2

/-- The real Wirtinger derivative `∂/∂z̄ = (∂/∂x + i ∂/∂y)/2`. -/
noncomputable def wirtingerBar (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ G z 1 + Complex.I * fderiv ℝ G z Complex.I) / 2

/-- The coefficient `gⱼₖ = ∂z^j ∂z̄^k G(0)`, so the Taylor monomial is
`gⱼₖ z^j z̄^k / (j! k!)`. -/
noncomputable def complexTaylorCoefficient (G : ℂ → ℂ) (j k : ℕ) : ℂ :=
  (wirtingerZ^[j] (wirtingerBar^[k] G)) 0

/-- The first Lyapunov coefficient in Kuznetsov's eigen-coordinate and time convention:
`ℓ₁(0) = Re(i g₂₀ g₁₁ + ω₀ g₂₁)/(2 ω₀²)`. -/
noncomputable def firstLyapunovCoefficient (G : ℂ → ℂ) (ω₀ : ℝ) : ℝ :=
  (Complex.I * complexTaylorCoefficient G 2 0 * complexTaylorCoefficient G 1 1 +
    (ω₀ : ℂ) * complexTaylorCoefficient G 2 1).re / (2 * ω₀ ^ 2)

/-- **Planar Hopf normal form and first Lyapunov coefficient.** A jointly `C⁵` real planar
family with an equilibrium at the origin and simple eigenvalues `α(μ) ± i ω(μ)`, with
`α(0) = 0` and `ω(0) > 0`, has a `C¹`, parameter-preserving local change of coordinates
with `C¹` inverse to `ẇ = (α(μ) + i ω(μ)) w + c(μ) w² w̄ + O(|w|⁴)`. The coefficient
and remainder are jointly `C¹` on their respective domains. Thus all quadratic terms and
the nonresonant cubic terms are removed.

The real-linear eigen-coordinate map `L` fixes the linear part at the critical parameter;
the nonlinear change is tangent to `L.symm` there. For `G(z) = L(F(L.symm z, 0))`, the critical
cubic coefficient is `c(0) = g₂₁/2 + i (g₂₀ g₁₁ - 2 |g₁₁|² - |g₀₂|²/3)/(2 ω₀)`.
The first Lyapunov coefficient is `Re(c(0))/ω₀`, with the explicit formula in
`firstLyapunovCoefficient`. Its numerical value is relative to this choice of eigen-coordinates.

The `C⁵` assumption is joint in state and parameter on an open neighbourhood. Continuity
of `ω` at zero selects the positive local eigenvalue branch: the unordered spectrum alone
does not fix its sign. No separate smoothness hypothesis on `α` is required. The conclusions
record the conservative finite class `C¹`; neither transversal crossing nor a nonzero
Lyapunov coefficient is required for this normal-form reduction.

Sources: Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory*, third edition, Springer
(2004), §3.5, Lemma 3.6 and equations (3.18)–(3.20),
https://doi.org/10.1007/978-1-4757-3978-7;
J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
Vector Fields*, Springer (1983), §3.4, equations (3.4.11) and (3.4.25),
https://doi.org/10.1007/978-1-4612-1140-2. -/
public theorem_wanted planar_hopf_normal_form
    (F : E 2 → ℝ → E 2) (α ωFn : ℝ → ℝ) (U : Set (E 2)) (I : Set ℝ)
    (hU : IsOpen U) (hU₀ : (0 : E 2) ∈ U) (hI : IsOpen I) (hI₀ : (0 : ℝ) ∈ I)
    (hF : ContDiffOn ℝ 5 (fun p : E 2 × ℝ => F p.1 p.2) (U ×ˢ I))
    (hω : ContinuousAt ωFn 0)
    (hequilibrium : ∀ μ ∈ I, F 0 μ = 0)
    (hspectrum : ∀ μ ∈ I,
      complexEigenvalues (fderiv ℝ (fun x => F x μ) 0) =
        (((α μ : ℂ) + Complex.I * (ωFn μ : ℂ)) ::ₘ
          ((α μ : ℂ) - Complex.I * (ωFn μ : ℂ)) ::ₘ (0 : Multiset ℂ)))
    (hα₀ : α 0 = 0) (hω₀ : 0 < ωFn 0) :
    ∃ (J : Set ℝ) (L : E 2 ≃L[ℝ] ℂ)
      (e : OpenPartialHomeomorph (ℝ × ℂ) (ℝ × E 2))
      (c : ℝ → ℂ) (R : ℝ × ℂ → ℂ),
      IsOpen J ∧ (0 : ℝ) ∈ J ∧ J ⊆ I ∧
      (∀ μ ∈ J, 0 < ωFn μ) ∧
      (∀ x : E 2, L (fderiv ℝ (fun y => F y 0) 0 x) =
        Complex.I * (ωFn 0 : ℂ) * L x) ∧
      e.source ⊆ J ×ˢ (Set.univ : Set ℂ) ∧ e.target ⊆ I ×ˢ U ∧
      ContDiffOn ℝ 1 (fun p => e p) e.source ∧
      ContDiffOn ℝ 1 (fun p => e.symm p) e.target ∧
      (∀ p ∈ e.source, (e p).1 = p.1) ∧
      (∀ μ ∈ J, (μ, (0 : ℂ)) ∈ e.source ∧ e (μ, 0) = (μ, 0)) ∧
      fderiv ℝ (fun z : ℂ => (e (0, z)).2) 0 = L.symm.toContinuousLinearMap ∧
      ContDiffOn ℝ 1 c J ∧ ContDiffOn ℝ 1 R e.source ∧
      (∀ μ ∈ J, Asymptotics.IsBigO (𝓝 (0 : ℂ))
        (fun w => R (μ, w)) (fun w : ℂ => ‖w‖ ^ 4)) ∧
      (∀ p ∈ e.source,
        F (e p).2 p.1 = fderiv ℝ (fun z : ℂ => (e (p.1, z)).2) p.2
          (((α p.1 : ℂ) + Complex.I * (ωFn p.1 : ℂ)) * p.2 +
            c p.1 * p.2 ^ 2 * starRingEnd ℂ p.2 + R p)) ∧
      (let G : ℂ → ℂ := fun z => L (F (L.symm z) 0)
       let g₂₀ := complexTaylorCoefficient G 2 0
       let g₁₁ := complexTaylorCoefficient G 1 1
       let g₀₂ := complexTaylorCoefficient G 0 2
       let g₂₁ := complexTaylorCoefficient G 2 1
       c 0 = g₂₁ / 2 + Complex.I / (2 * (ωFn 0 : ℂ)) *
         (g₂₀ * g₁₁ - 2 * (‖g₁₁‖ ^ 2 : ℝ) - (‖g₀₂‖ ^ 2 : ℝ) / 3) ∧
       (c 0).re / ωFn 0 = firstLyapunovCoefficient G (ωFn 0))

end MathlibExt.Dynamics.PlanarHopfNormalFormWanted
