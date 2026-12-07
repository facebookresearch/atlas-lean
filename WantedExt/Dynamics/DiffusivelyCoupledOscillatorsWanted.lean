/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib
public import MathlibExt.Combinatorics.EndpointMapMultigraph.WeightedLaplacian

@[expose] public section

namespace WantedExt.Dynamics.DiffusivelyCoupledOscillators

open Matrix
open scoped ContDiff
open EndpointMapMultigraph

/-- **Diffusively coupled oscillator field.** For $N$ identical $m$-dimensional oscillators with
internal dynamics $f$ and coupling (output) function $H$, coupled through the weighted graph
Laplacian $L$ of `EndpointMapMultigraph.laplacian` with strength $\sigma$, the $i$-th component
is $F(X)_i = f(X_i) - \sigma \sum_j L_{ij}\, H(X_j)$
(L. M. Pecora and T. L. Carroll, Equation (1)). -/
noncomputable def coupledField {m N : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]
    (end₁ end₂ : ι → Fin N) (w : ι → ℝ) (σ : ℝ)
    (f H : (Fin m → ℝ) → (Fin m → ℝ)) (X : Fin N → Fin m → ℝ) : Fin N → Fin m → ℝ :=
  fun i => f (X i) - σ • ∑ j, (laplacian end₁ end₂ w) i j • H (X j)

/-- **Linearized coupled field along a synchronous trajectory.** The linearization of
`coupledField` about $X(t)_i = s(t)$: with $A(t) = Df(s(t))$ and $B(t) = DH(s(t))$,
$(DF \cdot \delta)_i = A(t)\,\delta_i - \sigma \sum_j L_{ij}\, B(t)\,\delta_j$
(Pecora and Carroll, Equation (3)). -/
noncomputable def linearizedField {m N : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]
    (end₁ end₂ : ι → Fin N) (w : ι → ℝ) (σ : ℝ)
    (f H : (Fin m → ℝ) → (Fin m → ℝ)) (s : ℝ → Fin m → ℝ) (t : ℝ)
    (δ : Fin N → Fin m → ℝ) : Fin N → Fin m → ℝ :=
  fun i => fderiv ℝ f (s t) (δ i)
    - σ • ∑ j, (laplacian end₁ end₂ w) i j • fderiv ℝ H (s t) (δ j)

/-- **Decoupled modal variational field.** For a Laplacian eigenpair $L v = \lambda v$, modal
perturbations $v \otimes y$ evolve by the $m$-dimensional equation
$\dot{y} = Df(s)\,y - \sigma\lambda\, DH(s)\,y$ (Pecora and Carroll, Equation (4)). -/
noncomputable def modalField {m : ℕ}
    (f H : (Fin m → ℝ) → (Fin m → ℝ)) (s : ℝ → Fin m → ℝ) (t σ lam : ℝ)
    (y : Fin m → ℝ) : Fin m → ℝ :=
  fderiv ℝ f (s t) y - (σ * lam) • fderiv ℝ H (s t) y

/-- **Synchronous invariance and variational splitting for diffusively coupled oscillators.**
Let $N \ge 2$ identical smooth $m$-dimensional oscillators, with $m \ge 1$ (the source's
positive-dimensional convention; at $m = 0$ the state space is a singleton), internal dynamics
$f$ and coupling function $H$, be coupled through a symmetric graph Laplacian $L$ with
nonnegative weights by $\dot{x}_i = f(x_i) - \sigma \sum_j L_{ij}\, H(x_j)$. Because
$L \mathbf{1} = 0$ (`EndpointMapMultigraph.laplacian_mulVec_one`), the synchronous subspace
$x_1 = \cdots = x_N = s(t)$ is invariant: synchronized states evolve by the single-oscillator
field $f$, and synchronized curves solve the coupled system if and only if $s$ solves
$\dot{s} = f(s)$. The derivative of the coupled field at a synchronized state is the stated
linearized field. Linearizing about $s(t)$ in the orthonormal eigenbasis of $L$ decouples the
modes: along each eigenpair $L v = \lambda v$, modal perturbations $v \otimes y$ evolve by the
$m$-dimensional variational equation $\dot{y} = Df(s)\,y - \sigma\lambda\, DH(s)\,y$; every
eigenvalue is nonnegative (`EndpointMapMultigraph.posSemidef_laplacian`); sum-zero transverse
perturbations stay transverse; and there is a complete orthonormal eigenbasis whose longitudinal
mode is the normalized constant vector, with all remaining $N - 1$ modes transverse, in which
arbitrary perturbations satisfy the decoupled modal variational equations.

Sources: L. M. Pecora and T. L. Carroll, "Master stability functions for synchronized
coupled systems", _Physical Review Letters_ 80 (1998), no. 10, 2109–2112, Equations (1)–(4),
https://doi.org/10.1103/PhysRevLett.80.2109; A. Arenas, A. Díaz-Guilera, J. Kurths,
Y. Moreno, and C. Zhou, "Synchronization in complex networks", _Physics Reports_ 469 (2008),
no. 3, 93–153, Section 3.1, https://doi.org/10.1016/j.physrep.2008.09.002. -/
public theorem_wanted sync_invariance_variational_splitting
    {m N : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]
    (hN : 2 ≤ N) (hm : 1 ≤ m)
    (end₁ end₂ : ι → Fin N) (w : ι → ℝ) (hw : 0 ≤ w)
    (σ : ℝ) (f H : (Fin m → ℝ) → (Fin m → ℝ))
    (hf : ContDiff ℝ ∞ f) (hH : ContDiff ℝ ∞ H) :
    (∀ s : Fin m → ℝ, coupledField end₁ end₂ w σ f H (fun _ => s) = fun _ => f s)
      ∧ (∀ (J : Set ℝ) (s : ℝ → Fin m → ℝ),
          IsIntegralCurveOn (fun t _ => s t)
            (fun _ => coupledField end₁ end₂ w σ f H) J
            ↔ IsIntegralCurveOn s (fun _ => f) J)
      ∧ (∀ (s : ℝ → Fin m → ℝ) (t : ℝ) (δ : Fin N → Fin m → ℝ),
          fderiv ℝ (coupledField end₁ end₂ w σ f H) (fun _ => s t) δ
            = linearizedField end₁ end₂ w σ f H s t δ)
      ∧ (∀ (s : ℝ → Fin m → ℝ) (t : ℝ) (lam : ℝ) (v : Fin N → ℝ),
          (laplacian end₁ end₂ w) *ᵥ v = lam • v →
          ∀ y : Fin m → ℝ,
            linearizedField end₁ end₂ w σ f H s t (fun i => v i • y)
              = fun i => v i • modalField f H s t σ lam y)
      ∧ (∀ (lam : ℝ) (v : Fin N → ℝ),
          (laplacian end₁ end₂ w) *ᵥ v = lam • v → v ≠ 0 → 0 ≤ lam)
      ∧ (∀ (s : ℝ → Fin m → ℝ) (t : ℝ) (δ : Fin N → Fin m → ℝ),
          (∑ i, δ i) = 0 →
          ∑ i, linearizedField end₁ end₂ w σ f H s t δ i = 0)
      ∧ (∃ (ι₀ : Fin N) (e : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
          (lam : Fin N → ℝ),
          ⇑(e ι₀) = (Real.sqrt (N : ℝ))⁻¹ • 1
          ∧ (∀ k, (laplacian end₁ end₂ w) *ᵥ ⇑(e k) = lam k • ⇑(e k))
          ∧ lam ι₀ = 0
          ∧ (∀ k, k ≠ ι₀ → ∑ i, ⇑(e k) i = 0)
          ∧ (∀ k, 0 ≤ lam k)
          ∧ (∀ (s : ℝ → Fin m → ℝ) (t : ℝ) (δ : Fin N → Fin m → ℝ) (k : Fin N),
              (fun a => ∑ i, ⇑(e k) i * (linearizedField end₁ end₂ w σ f H s t δ) i a)
                = modalField f H s t σ (lam k)
                    (fun a => ∑ i, ⇑(e k) i * δ i a)))

end WantedExt.Dynamics.DiffusivelyCoupledOscillators
