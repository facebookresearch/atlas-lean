/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Geometry.LiouvilleArnoldWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Function.Jacobian

/-! # Liouville's theorem for time-dependent Hamiltonian flows -/

@[expose] public section

open Set MeasureTheory
open MathlibExt.Geometry.LiouvilleArnoldWanted.Geometry.LiouvilleArnold

namespace WantedExt.Physics
namespace LiouvilleHamiltonianFlow

/-- For a real function $f$ on $\mathbb R^{2n}$, the derivative in coordinate $j$ at $x$ is
$Df(x)[e_j]$, where $e_j$ is the coordinate unit vector. Its value is zero if $f$ is not Fréchet
differentiable at $x$. -/
noncomputable def coordinateDerivative {n : ℕ} (f : E n → ℝ)
    (j : Fin (2 * n)) (x : E n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))

/-- In coordinates $(p,q)$ the Hamiltonian vector at $(x,t)$ has components
$\dot p_i=-D_xH(x,t)[e_{q_i}]$ and $\dot q_i=D_xH(x,t)[e_{p_i}]$. Here $D_x$ is the full spatial
derivative at fixed time; the vector is zero when that derivative does not exist. -/
noncomputable def hamiltonianVectorField {n : ℕ} (H : E n × ℝ → ℝ)
    (t : ℝ) (x : E n) : E n :=
  ∑ i : Fin n,
    (coordinateDerivative (fun y => H (y, t)) (idxP i) x •
        EuclideanSpace.single (idxQ i) (1 : ℝ) -
      coordinateDerivative (fun y => H (y, t)) (idxQ i) x •
        EuclideanSpace.single (idxP i) (1 : ℝ))

/-- For a family of open partial homeomorphisms $\Phi_t$ and a set of times $I$, the space-time
domain consists of the pairs $(x,t)$ such that $t\in I$ and $x$ belongs to the source of
$\Phi_t$. -/
def flowDomain {n : ℕ} (Φ : ℝ → OpenPartialHomeomorph (E n) (E n))
    (I : Set ℝ) : Set (E n × ℝ) :=
  {z | z.2 ∈ I ∧ z.1 ∈ (Φ z.2).source}

end LiouvilleHamiltonianFlow

open LiouvilleHamiltonianFlow

/-- **Liouville's theorem for Hamiltonian flows.** Let `U ⊆ ℝ²ⁿ` be open, `I` a nonempty
open interval, and `H : U × I → ℝ` jointly `C²`. Hamilton's vector field has divergence
`∑ᵢ (∂qᵢ ∂pᵢ H - ∂pᵢ ∂qᵢ H) = 0`. Divergence is the trace of its spatial derivative.

For any initial time `s ∈ I`, write `Φ t = Φₜ,ₛ`. A local flow is represented by open partial
homeomorphisms with source and target in `U`, identity at `s`, an open space-time domain,
`C¹` dependence on initial position and time, and trajectories satisfying Hamilton's equations.
Each trajectory's time domain is an interval containing `s`. These are the usual local-flow
conditions for a `C¹` vector field; they impose neither autonomy nor completeness. The interval
condition connects each defined endpoint to the identity at the initial time.

Every such map has `det D(Φ t) = 1` on its source and preserves Lebesgue measure of every Borel
subset `D` of that source. If `ρₛ` is nonnegative and integrable on `U`, and `ρₜ = ρₛ ∘ (Φ t)⁻¹`
on the target, its integral over `Φ t '' D` equals that of `ρₛ` over `D`. If a density `ρ(x,t)`
is jointly `C¹` on the space-time image `{z | z.2 ∈ I ∧ z.1 ∈ (Φ z.2).target}` and satisfies
this transport relation for every time, it obeys `∂ₜρ + ∑ᵢ (∂qᵢρ ∂pᵢH - ∂pᵢρ ∂qᵢH) = 0` there.
The reused Poisson bracket has the opposite sign to Tong's convention, so this equation is
written `∂ₜρ = poissonBracket ρ H`. Functions are extended arbitrarily outside their stated open
domains; all derivative and transport assertions are restricted to those domains.

Sources: D. Tong, *Classical Dynamics*, University of Cambridge lecture notes, §4.2,
Eqs. (4.42)–(4.50), §4.2.1, Eqs. (4.53)–(4.54), and §4.3, Eq. (4.60)
(https://www.damtp.cam.ac.uk/user/tong/dynamics/clas.pdf);
V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Springer, 1989,
Chapter 3, §16 (https://doi.org/10.1007/978-1-4757-2063-1);
L. Susskind and G. Hrabovsky, *The Theoretical Minimum*, Basic Books, 2013, Lectures 9–10. -/
public theorem_wanted liouville_hamiltonian_flow
    {n : ℕ} (U : Set (E n)) (I : Set ℝ) (_hU : IsOpen U)
    (_hI : IsOpen I ∧ I.OrdConnected ∧ I.Nonempty)
    (H : E n × ℝ → ℝ) (_hH : ContDiffOn ℝ 2 H (U ×ˢ I)) :
    (∀ t ∈ I, ∀ x ∈ U,
      LinearMap.trace ℝ (E n) (fderiv ℝ (hamiltonianVectorField H t) x).toLinearMap =
        ∑ i : Fin n,
          (coordinateDerivative (coordinateDerivative (fun y => H (y, t)) (idxP i))
              (idxQ i) x -
            coordinateDerivative (coordinateDerivative (fun y => H (y, t)) (idxQ i))
              (idxP i) x) ∧
      (∑ i : Fin n,
        (coordinateDerivative (coordinateDerivative (fun y => H (y, t)) (idxP i))
            (idxQ i) x -
          coordinateDerivative (coordinateDerivative (fun y => H (y, t)) (idxQ i))
            (idxP i) x)) = 0) ∧
    ∀ (s : ℝ) (_hs : s ∈ I) (Φ : ℝ → OpenPartialHomeomorph (E n) (E n))
      (_hDomain : IsOpen (flowDomain Φ I))
      (_hWithin : ∀ t ∈ I, (Φ t).source ⊆ (Φ s).source ∧ (Φ t).target ⊆ U)
      (_hInitial : (Φ s).source ⊆ U ∧ ∀ x ∈ (Φ s).source, Φ s x = x)
      (_hIntervals : ∀ x ∈ (Φ s).source, ({t | t ∈ I ∧ x ∈ (Φ t).source} : Set ℝ).OrdConnected)
      (_hSmooth : ContDiffOn ℝ 1 (fun z : E n × ℝ => Φ z.2 z.1) (flowDomain Φ I))
      (_hODE : ∀ x ∈ (Φ s).source, IsIntegralCurveOn (fun t => Φ t x) (hamiltonianVectorField H)
        {t | t ∈ I ∧ x ∈ (Φ t).source}),
      (∀ t ∈ I, ∀ x ∈ (Φ t).source, (fderiv ℝ (Φ t) x).det = 1) ∧
      (∀ t ∈ I, ∀ D : Set (E n), MeasurableSet D → D ⊆ (Φ t).source →
        volume (Φ t '' D) = volume D) ∧
      ∀ (ρs : E n → ℝ) (_hNonneg : ∀ x ∈ U, 0 ≤ ρs x)
        (_hIntegrable : IntegrableOn ρs U volume),
        (∀ t ∈ I, ∀ (D : Set (E n)) (_hD : MeasurableSet D) (_hDsub : D ⊆ (Φ t).source)
          (ρt : E n → ℝ) (_hTransport : ∀ y ∈ (Φ t).target, ρt y = ρs ((Φ t).symm y)),
          (∫ y in Φ t '' D, ρt y ∂volume) = ∫ x in D, ρs x ∂volume) ∧
        ∀ (ρ : E n × ℝ → ℝ)
          (_hρ : ContDiffOn ℝ 1 ρ {z | z.2 ∈ I ∧ z.1 ∈ (Φ z.2).target})
          (_hTransport : ∀ t ∈ I, ∀ y ∈ (Φ t).target, ρ (y, t) = ρs ((Φ t).symm y)),
          ∀ t ∈ I, ∀ y ∈ (Φ t).target,
            deriv (fun τ => ρ (y, τ)) t =
              poissonBracket (fun x => ρ (x, t)) (fun x => H (x, t)) y

end WantedExt.Physics
