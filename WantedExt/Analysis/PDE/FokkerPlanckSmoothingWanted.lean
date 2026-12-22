/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Prod
public import MathlibExt.Analysis.PDE.CylinderSobolev

/-!
# Smoothing for a Fokker–Planck equation with absorption

The drift is the weak gradient of a potential. The lower bound is on its **Laplacian**,
not on its Hessian as a quadratic form. Spatial derivatives in the evolution equation
fall on the test function, so no classical derivatives of the density are required.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (MemSobolevOn IsWeakDerivOn IsWeakLaplacianOn cylinder)

namespace FokkerPlanck

/-- **Formalize Fokker-Planck smoothing under a lower bound on the potential's Laplacian**
In each dimension $d\ge1$ there is a finite constant $C(d)>0$ with the following property.
The initial density $\rho(0)$ on $\mathbb R^d$ belongs to $L^1\cap L^\infty$ and may change sign.
The absorption $h$ is nonnegative almost everywhere and essentially bounded on space-time
$[0,\infty)\times\mathbb R^d$.
At every $t\ge0$, the spatial potential $\Phi(t)$ is in $H^2_{\rm loc}$ (that is, in $H^2$ on
all balls centered at the origin), and $b(t)$ is its weak spatial gradient.
The field $b$ is essentially bounded on space-time.
For some $\gamma>0$, at every $t\ge0$ the weak Laplacian of $\Phi(t)$ is at least $-\gamma$
almost everywhere in space.
Let $\rho$ be a finite-mass solution of $\partial_t\rho=\Delta\rho-\nabla\cdot(\rho b)-h\rho$:
its time slices are integrable, it is integrable on each finite time strip, and for every
smooth compactly supported spatial test $\psi$ and every $t\ge0$ it satisfies
$\int\rho(t)\psi=\int\rho(0)\psi+\int_0^t\!\int\rho(\Delta\psi+b\cdot\nabla\psi-h\psi)$.
Then $\|\rho(t)\|_\infty\le C(d)\max\{t^{-d/2},\gamma^{d/2}\}\|\rho(0)\|_1$ for every $t\ge0$.
The norms and powers take values in the extended nonnegative reals: at $t=0$ the negative
power is infinite, and an infinite factor times zero mass is zero.

Sources: Alexander Kiselev, Fedor Nazarov, Lenya Ryzhik and Yao Yao, *Chemotaxis and reactions
in biology*, arXiv:2004.06441v1 (2020), Theorem 3.1, equations (3.1)–(3.2) and Appendix A.1,
<https://arxiv.org/abs/2004.06441v1>. -/
theorem_wanted eLpNorm_top_le_of_laplacian_lower_bound (d : ℕ) :
    0 < d → ∃ C : ℝ≥0, 0 < C ∧
      ∀ (Φ h ρ : ℝ → E d → ℝ) (b : ℝ → E d → E d) (γ : ℝ),
        let μ : Measure (ℝ × E d) := volume.restrict (Ici 0 ×ˢ univ)
        MemLp (ρ 0) 1 volume → MemLp (ρ 0) ∞ volume →
        MemLp (Function.uncurry h) ∞ μ → (∀ᵐ p ∂μ, 0 ≤ h p.1 p.2) →
        (∀ t ≥ 0, ∀ R > 0, MemSobolevOn 2 2 (Metric.ball 0 R) (Φ t)) →
        (∀ t ≥ 0, ∀ i : Fin d, IsWeakDerivOn univ (Pi.single i 1) (Φ t) (fun x => b t x i)) →
        MemLp (Function.uncurry b) ∞ μ → 0 < γ →
        (∀ t ≥ 0, ∃ L : E d → ℝ, IsWeakLaplacianOn univ (Φ t) L ∧ ∀ᵐ x ∂volume, -γ ≤ L x) →
        (∀ t > 0, Integrable (ρ t)) →
        (∀ T > 0, IntegrableOn (Function.uncurry ρ) (cylinder T univ)) →
        (∀ ψ : E d → ℝ, IsTestFunctionOn univ ψ → ∀ t ≥ 0,
          (∫ x, ρ t x * ψ x) = (∫ x, ρ 0 x * ψ x) +
            ∫ p in cylinder t univ, ρ p.1 p.2 *
              ((∑ i, partialDeriv i (partialDeriv i ψ) p.2) +
                (∑ i, b p.1 p.2 i * partialDeriv i ψ p.2) - h p.1 p.2 * ψ p.2)) →
        ∀ t ≥ 0, eLpNorm (ρ t) ∞ volume ≤ (C : ℝ≥0∞) *
          max (ENNReal.ofReal t ^ (-((d : ℝ) / 2))) (ENNReal.ofReal γ ^ ((d : ℝ) / 2)) *
          eLpNorm (ρ 0) 1 volume

end FokkerPlanck
