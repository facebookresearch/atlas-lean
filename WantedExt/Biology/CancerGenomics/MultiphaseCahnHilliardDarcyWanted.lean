/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy
public import Domains.Biology.CancerGenomics.TwoPhaseSharpInterface

/-!
# Energy identity of the multiphase Cahn–Hilliard–Darcy tumour model

For a smooth solution of the multiphase Cahn–Hilliard–Darcy model of Garcke, Lam, Nürnberg and
Sitka (`Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy.IsSmoothSolution`) on an open
time set and a bounded open domain $\Omega$, the free energy satisfies the energy identity of
the source's Theorem 2.1, with its boundary integrals written as the volume integral of the
divergence of the energy flux; without source terms and with vanishing boundary terms the free
energy is non-increasing. The interface profile $\tanh(z / \sqrt 2)$ is the only solution of
$\phi'' = \phi^3 - \phi$ with $\phi(\pm\infty) = \pm 1$ and $\phi(0) = 0$.

## Source

H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, *A multiphase Cahn–Hilliard–Darcy model for tumour
growth with necrosis*, Math. Models Methods Appl. Sci. 28 (2018) 525–577, arXiv:1701.06656.
Equation, theorem and section numbers follow arXiv:1701.06656v1.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.MultiphaseCahnHilliardDarcyWanted

open MeasureTheory Filter Topology
open Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy

/-- **Energy identity of the multiphase Cahn–Hilliard–Darcy model.** Let $I \subseteq \mathbb R$
be open, let $\Omega \subseteq \mathbb R^d$ be open and bounded, let $P$ be model data (`Model`:
$K, A, B > 0$ and smooth $\Psi$, $a$, $N$, $C$, $D$), and let the fields
$X = (v, p, \varphi, \mu, \sigma)$ be a smooth solution on $I \times \Omega$
(`IsSmoothSolution`: every field is smooth on $\mathbb R \times \mathbb R^d$, and
$\sum_i \varphi_i = 1$ and the five equations of the model hold at every
$(t, x) \in I \times \Omega$). Then at every $t \in I$ the free energy
$\mathcal E(t) = \int_\Omega A\,\Psi(\varphi) + B\,a(\varphi, \nabla\varphi)
+ N(\varphi, \sigma)\,dx$ has the derivative

$$\frac{d\mathcal E}{dt} = \int_\Omega \Big( -C\nabla(\mathbb P\mu) : \nabla(\mathbb P\mu)
- D\nabla N_{,\sigma} : \nabla N_{,\sigma} - \frac{|v|^2}{K}
+ S \cdot N_{,\sigma} + U \cdot \mathbb P\mu
- (\mathbf 1 \cdot U)\big(\varphi \cdot \mathbb P\mu + \sigma \cdot N_{,\sigma} - N - p\big)
+ \operatorname{div} F \Big)\,dx,$$

where $F$ is the energy flux `energyFlux`,
$F = (C\nabla(\mathbb P\mu))^\top \mathbb P\mu + B (\mathbb P a_{,\nabla\varphi})^\top
\partial_t\varphi + (D\nabla N_{,\sigma})^\top N_{,\sigma} - (N + p)\,v$; the term
$\int_\Omega \operatorname{div} F\,dx$ takes the place of the source's boundary integrals.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Theorem 2.1, with the source terms as in its proof, Eqs. (2.36)–(2.40). -/
public theorem_wanted hasDerivAt_freeEnergy {L M d : ℕ} (P : Model L M d) (X : State L M d)
    {I : Set ℝ} {Ω : Set (Fin d → ℝ)} (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hX : IsSmoothSolution P X I Ω) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (freeEnergy P X Ω)
      (∫ x in Ω, (-dissipation P X t x + sourcePower P X t x - volumeChangePower P X t x +
        spatialDiv (energyFlux P X t) x)) t

/-- **The free energy is non-increasing without sources.** Let $I \subseteq \mathbb R$ be open
and convex, let $\Omega \subseteq \mathbb R^d$ be open and bounded, let $P$ be model data
(`Model`) whose mobility tensors are positive semidefinite,
$\sum_{i,j} C_{ij}(u, s)\,\xi_j \xi_i \ge 0$ and $\sum_{m,l} D_{ml}(u, s)\,\eta_l \eta_m \ge 0$
for all $u$, $s$, $\xi$ and $\eta$, and let $X$ be a smooth solution on $I \times \Omega$
(`IsSmoothSolution`) with no source terms, $U(\varphi, \sigma) = 0$ and
$S(\varphi, \sigma) = 0$ at every $(t, x) \in I \times \Omega$, and with vanishing boundary
terms, $\int_\Omega \operatorname{div} F(t, x)\,dx = 0$ at every $t \in I$ for the energy flux
$F$ = `energyFlux`. Then the free energy $\mathcal E$ is antitone on $I$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Remark 2.1. -/
public theorem_wanted antitoneOn_freeEnergy {L M d : ℕ} (P : Model L M d) (X : State L M d)
    {I : Set ℝ} {Ω : Set (Fin d → ℝ)} (hI : IsOpen I) (hIc : Convex ℝ I) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hX : IsSmoothSolution P X I Ω)
    (hC : ∀ u s (ξ : Fin L → ℝ), 0 ≤ ∑ i, ∑ j, P.C u s i j * ξ j * ξ i)
    (hD : ∀ u s (η : Fin M → ℝ), 0 ≤ ∑ m, ∑ l, P.D u s m l * η l * η m)
    (hU : ∀ t ∈ I, ∀ x ∈ Ω, P.U (X.φ t x) (X.σ t x) = 0)
    (hS : ∀ t ∈ I, ∀ x ∈ Ω, P.S (X.φ t x) (X.σ t x) = 0)
    (hflux : ∀ t ∈ I, ∫ x in Ω, spatialDiv (energyFlux P X t) x = 0) :
    AntitoneOn (freeEnergy P X Ω) I

/-- **Uniqueness of the interface profile.** Let $\phi : \mathbb R \to \mathbb R$ be
differentiable, with a derivative $\phi'$ that has derivative $\phi'' = \phi^3 - \phi$ at every
point (that is $\phi'' = \tilde\Psi'(\phi)$ for $\tilde\Psi(s) = \frac14 (1 - s^2)^2$), with
$\phi(z) \to -1$ as $z \to -\infty$, $\phi(z) \to 1$ as $z \to \infty$, and $\phi(0) = 0$. Then
$\phi(z) = \tanh(z / \sqrt 2)$ for every $z$ (`interfaceProfile`).

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 3.3. -/
public theorem_wanted eq_interfaceProfile (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ)
    (hφ' : ∀ z, HasDerivAt (deriv φ) (φ z ^ 3 - φ z) z)
    (hbot : Tendsto φ atBot (𝓝 (-1))) (htop : Tendsto φ atTop (𝓝 1)) (h0 : φ 0 = 0) :
    φ = interfaceProfile

end WantedExt.Biology.CancerGenomics.MultiphaseCahnHilliardDarcyWanted
