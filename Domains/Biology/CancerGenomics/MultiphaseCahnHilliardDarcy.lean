/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.Analysis.Calculus.HigherPartials

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiphase Cahn–Hilliard–Darcy tumour model

A tissue of $L$ cell phases with volume fractions $\varphi = (\varphi_1, \dots, \varphi_L)$,
$\sum_i \varphi_i = 1$, carries $M$ chemical species $\sigma$ and moves with a volume-averaged
velocity $v$ in a domain $\Omega \subseteq \mathbb R^d$. With the Ginzburg–Landau free energy

$$\mathcal E(\varphi, \sigma) = \int_\Omega A\,\Psi(\varphi) + B\,a(\varphi, \nabla\varphi)
+ N(\varphi, \sigma)\,dx$$

and the projection $\mathbb P f = f - \frac1L (\mathbf 1 \cdot f)\,\mathbf 1$, the model of
Garcke, Lam, Nürnberg and Sitka (their system (2.35)) is

* $\operatorname{div} v = \mathbf 1 \cdot U(\varphi, \sigma)$,
* $v = -K \nabla p + K (\nabla\varphi)^\top (\mu - N_{,\varphi})$,
* $\partial_t \varphi + \operatorname{div}(\varphi \otimes v)
  = \operatorname{div}(C(\varphi, \sigma) \nabla(\mathbb P \mu)) + U(\varphi, \sigma)$,
* $\mu = B\,a_{,\varphi} - B \operatorname{div} a_{,\nabla\varphi} + A\,\Psi_{,\varphi} +
  N_{,\varphi}$,
* $\partial_t \sigma + \operatorname{div}(\sigma \otimes v)
  = \operatorname{div}(D(\varphi, \sigma) \nabla N_{,\sigma}) + S(\varphi, \sigma)$.

This file defines the model data, its smooth solutions on a time set and a spatial set, the free
energy and the densities of its dissipation, source power, volume-change power and energy flux,
and the mobility tensor (2.43) built from bare mobilities. It proves the identities of the
projection $\mathbb P$, the compatibility condition (2.29) and the quadratic-form identity of the
mobility tensor (2.43), and nonnegativity of the dissipation density.

## Conventions

Phases are indexed by `i j : Fin L`, species by `m l : Fin M` and space coordinates by
`k : Fin d`. A field is a function of time `t : ℝ` and position `x : Fin d → ℝ`. Spatial partial
derivatives are `MetaMathlibExt.partialDeriv` (the derivative of a coordinate slice, `0` where the
slice is not differentiable) and time derivatives are `deriv` of the time slice. For a tensor $A$
with rows $A_i$, $(\operatorname{div} A)_i = \sum_k \partial_k A_{ik}$ and
$A : B = \sum_{i,k} A_{ik} B_{ik}$.

## Source

H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, *A multiphase Cahn–Hilliard–Darcy model for tumour
growth with necrosis*, Math. Models Methods Appl. Sci. 28 (2018) 525–577, arXiv:1701.06656.
Equation, theorem and section numbers follow arXiv:1701.06656v1.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy

open MetaMathlibExt MeasureTheory
open scoped ContDiff

variable {L M d n : ℕ}

/-! ### The projection onto the tangent space of the simplex -/

/-- **Projection onto the tangent space of the Gibbs simplex.** For $f \in \mathbb R^L$,
$(\mathbb P f)_i = f_i - \frac1L \sum_j f_j$, that is
$\mathbb P f = f - \frac1L (\mathbf 1 \cdot f)\,\mathbf 1$, the source's projection
$\mathbb P$ for the tangent space $\{\xi \in \mathbb R^L : \sum_i \xi_i = 0\}$ of the simplex;
for $L = 0$ the space $\mathbb R^L$ is $\{0\}$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Eqs. (2.17) and (2.19). -/
noncomputable def tangentProj (f : Fin L → ℝ) : Fin L → ℝ := fun i => f i - (∑ j, f j) / L

/-- **Tangent projections sum to zero.** For $L \ne 0$ and every $f \in \mathbb R^L$,
$\sum_i (\mathbb P f)_i = 0$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Eqs. (2.17) and (2.19). -/
theorem sum_tangentProj (hL : L ≠ 0) (f : Fin L → ℝ) : ∑ i, tangentProj f i = 0 := by
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
  have h : (L : ℝ) * ((∑ j, f j) / L) = ∑ j, f j := by
    rw [mul_comm]; exact div_mul_cancel₀ _ hL'
  simp only [tangentProj, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, h, sub_self]

/-- **Pairing with a tangent vector ignores the projection.** For every $f \in \mathbb R^L$ and
every $\xi \in \mathbb R^L$ with $\sum_i \xi_i = 0$,
$\sum_i (\mathbb P f)_i\,\xi_i = \sum_i f_i\,\xi_i$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 2.3, the identity after Eq. (2.26). -/
theorem tangentProj_dot_of_sum_eq_zero (f ξ : Fin L → ℝ) (hξ : ∑ i, ξ i = 0) :
    ∑ i, tangentProj f i * ξ i = ∑ i, f i * ξ i := by
  simp only [tangentProj, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hξ, mul_zero,
    sub_zero]

/-- **The tangent projection is idempotent.** For $L \ne 0$ and every $f \in \mathbb R^L$,
$\mathbb P(\mathbb P f) = \mathbb P f$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Eq. (2.19). -/
theorem tangentProj_tangentProj (hL : L ≠ 0) (f : Fin L → ℝ) :
    tangentProj (tangentProj f) = tangentProj f := by
  funext i
  change tangentProj f i - (∑ j, tangentProj f j) / L = tangentProj f i
  rw [sum_tangentProj hL, zero_div, sub_zero]

/-! ### Differential operators -/

/-- **Spatial gradient of a vector-valued field.** For $w : \mathbb R^d \to \mathbb R^n$,
$(\nabla w)_{ik}(x) = \partial_k w_i(x)$, where $\partial_k$ is the coordinate partial derivative
`MetaMathlibExt.partialDeriv` ($0$ where the coordinate slice is not differentiable).

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, the notation $\nabla\varphi = (\partial_{x_k}\varphi_i)$ after Eq. (2.18). -/
noncomputable def spatialGrad (w : (Fin d → ℝ) → Fin n → ℝ) (x : Fin d → ℝ) : Fin n → Fin d → ℝ :=
  fun i k => partialDeriv (fun y => w y i) k x

/-- **Divergence of a vector field.** For $w : \mathbb R^d \to \mathbb R^d$,
$\operatorname{div} w(x) = \sum_k \partial_k w_k(x)$, where $\partial_k$ is the coordinate partial
derivative `MetaMathlibExt.partialDeriv` ($0$ where the coordinate slice is not
differentiable).

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, the definition of the divergence after Eq. (2.13). -/
noncomputable def spatialDiv (w : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ k, partialDeriv (fun y => w y k) k x

/-- **Time derivative of a field.** For $f : \mathbb R \times \mathbb R^d \to \mathbb R^n$,
$(\partial_t f)_i(t, x)$ is the derivative of $s \mapsto f_i(s, x)$ at $s = t$ ($0$ where this
slice is not differentiable).

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Eq. (2.35). -/
noncomputable def timeDeriv (f : ℝ → (Fin d → ℝ) → Fin n → ℝ) (t : ℝ) (x : Fin d → ℝ) : Fin n → ℝ :=
  fun i => deriv (fun s => f s x i) t

/-- **Phase derivatives of the gradient energy.** For
$a : \mathbb R^L \times \mathbb R^{L \times d} \to \mathbb R$, $(a_{,\varphi})_i(u, G)$ is the
partial derivative of $u' \mapsto a(u', G)$ in the coordinate $u'_i$ at $u$
(`MetaMathlibExt.partialDeriv`).

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Eq. (2.26). -/
noncomputable def gradEnergyPhase (a : (Fin L → ℝ) → (Fin L → Fin d → ℝ) → ℝ) (u : Fin L → ℝ)
    (G : Fin L → Fin d → ℝ) (i : Fin L) : ℝ :=
  partialDeriv (fun u' => a u' G) i u

/-- **Gradient derivatives of the gradient energy.** For
$a : \mathbb R^L \times \mathbb R^{L \times d} \to \mathbb R$,
$(a_{,\nabla\varphi})_{ik}(u, G)$ is the derivative at $s = 0$ of $s \mapsto a(u, G + s E_{ik})$,
where $E_{ik}$ is the matrix unit with entry $1$ at $(i, k)$ ($0$ where this function is not
differentiable at $0$).

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, the notation $(a_{,\nabla\varphi})_{ik}$ after Eq. (2.24). -/
noncomputable def gradEnergyGrad (a : (Fin L → ℝ) → (Fin L → Fin d → ℝ) → ℝ) (u : Fin L → ℝ)
    (G : Fin L → Fin d → ℝ) : Fin L → Fin d → ℝ :=
  fun i k => deriv (fun s : ℝ => a u (G + s • (Pi.single i (Pi.single k (1 : ℝ) : Fin d → ℝ) :
    Fin L → Fin d → ℝ))) 0

/-- **Phase derivatives of the chemical free energy.** For
$N : \mathbb R^L \times \mathbb R^M \to \mathbb R$, $(N_{,\varphi})_i(u, s)$ is the partial
derivative of $u' \mapsto N(u', s)$ in the coordinate $u'_i$ at $u$
(`MetaMathlibExt.partialDeriv`).

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, the definition of $N_{,\varphi}$ after Eq. (2.24). -/
noncomputable def chemPhase (N : (Fin L → ℝ) → (Fin M → ℝ) → ℝ) (u : Fin L → ℝ) (s : Fin M → ℝ)
    (i : Fin L) : ℝ :=
  partialDeriv (fun u' => N u' s) i u

/-- **Species derivatives of the chemical free energy.** For
$N : \mathbb R^L \times \mathbb R^M \to \mathbb R$, $(N_{,\sigma})_m(u, s)$ is the partial
derivative of $N(u, \cdot)$ in the coordinate $s_m$ at $s$ (`MetaMathlibExt.partialDeriv`).

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, the definition of $N_{,\sigma}$ after Eq. (2.24). -/
noncomputable def chemSpecies (N : (Fin L → ℝ) → (Fin M → ℝ) → ℝ) (u : Fin L → ℝ) (s : Fin M → ℝ)
    (m : Fin M) : ℝ :=
  partialDeriv (N u) m s

/-! ### The model and its smooth solutions -/

/-- **Data of the multiphase Cahn–Hilliard–Darcy model.** A permeability $K > 0$, free-energy
coefficients $A, B > 0$, a potential $\Psi : \mathbb R^L \to \mathbb R$, a gradient energy
$a(\varphi, \nabla\varphi)$, a chemical free energy $N(\varphi, \sigma)$, mobility tensors
$C(\varphi, \sigma) \in \mathbb R^{L \times L}$ and $D(\varphi, \sigma) \in \mathbb R^{M \times M}$,
and mass exchange terms $U(\varphi, \sigma) \in \mathbb R^L$ and
$S(\varphi, \sigma) \in \mathbb R^M$. The functions $\Psi$, $a$, $N$ and every entry of $C$ and
$D$ are `ContDiff ℝ ∞` on the whole space of their arguments. The source's assumptions on the
wells of $\Psi$ and on the sign and column sums of $C$ and $D$ are not fields of this structure.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Eqs. (2.18), (2.28c) and (2.35). -/
structure Model (L M d : ℕ) where
  /-- The permeability `K`. -/
  K : ℝ
  /-- The coefficient `A` of the potential. -/
  A : ℝ
  /-- The coefficient `B` of the gradient energy. -/
  B : ℝ
  /-- The multi-well potential `Ψ`. -/
  Ψ : (Fin L → ℝ) → ℝ
  /-- The gradient energy density `a(φ, ∇φ)`. -/
  a : (Fin L → ℝ) → (Fin L → Fin d → ℝ) → ℝ
  /-- The chemical free energy density `N(φ, σ)`. -/
  N : (Fin L → ℝ) → (Fin M → ℝ) → ℝ
  /-- The phase mobility tensor `C(φ, σ)`. -/
  C : (Fin L → ℝ) → (Fin M → ℝ) → Matrix (Fin L) (Fin L) ℝ
  /-- The species mobility tensor `D(φ, σ)`. -/
  D : (Fin L → ℝ) → (Fin M → ℝ) → Matrix (Fin M) (Fin M) ℝ
  /-- The phase mass exchange terms `U(φ, σ)`. -/
  U : (Fin L → ℝ) → (Fin M → ℝ) → Fin L → ℝ
  /-- The species source terms `S(φ, σ)`. -/
  S : (Fin L → ℝ) → (Fin M → ℝ) → Fin M → ℝ
  K_pos : 0 < K
  A_pos : 0 < A
  B_pos : 0 < B
  contDiff_Ψ : ContDiff ℝ ∞ Ψ
  contDiff_a : ContDiff ℝ ∞ fun z : (Fin L → ℝ) × (Fin L → Fin d → ℝ) => a z.1 z.2
  contDiff_N : ContDiff ℝ ∞ fun z : (Fin L → ℝ) × (Fin M → ℝ) => N z.1 z.2
  contDiff_C : ∀ i j, ContDiff ℝ ∞ fun z : (Fin L → ℝ) × (Fin M → ℝ) => C z.1 z.2 i j
  contDiff_D : ∀ m l, ContDiff ℝ ∞ fun z : (Fin L → ℝ) × (Fin M → ℝ) => D z.1 z.2 m l

/-- **Fields of the multiphase model.** The velocity $v$, the pressure $p$, the volume fractions
$\varphi$, the chemical potentials $\mu$ and the species densities $\sigma$, each a function of
time $t \in \mathbb R$ and position $x \in \mathbb R^d$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Eq. (2.35). -/
structure State (L M d : ℕ) where
  /-- The volume-averaged velocity `v`. -/
  v : ℝ → (Fin d → ℝ) → Fin d → ℝ
  /-- The pressure `p`. -/
  p : ℝ → (Fin d → ℝ) → ℝ
  /-- The volume fractions `φ`. -/
  φ : ℝ → (Fin d → ℝ) → Fin L → ℝ
  /-- The chemical potentials `μ`. -/
  μ : ℝ → (Fin d → ℝ) → Fin L → ℝ
  /-- The species densities `σ`. -/
  σ : ℝ → (Fin d → ℝ) → Fin M → ℝ

/-- **Projected chemical potential.** The field $\mathbb P\mu(t, x)$, the tangent projection
`tangentProj` of $\mu(t, x)$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Eqs. (2.19) and (2.35c). -/
noncomputable def projChemPot (X : State L M d) (t : ℝ) (x : Fin d → ℝ) : Fin L → ℝ :=
  tangentProj (X.μ t x)

/-- **Species chemical potential.** The field $N_{,\sigma}(\varphi(t, x), \sigma(t, x))$, with
$N_{,\sigma}$ as in `chemSpecies`.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Eqs. (2.28b) and (2.35e). -/
noncomputable def speciesPot (P : Model L M d) (X : State L M d) (t : ℝ) (x : Fin d → ℝ) :
    Fin M → ℝ :=
  chemSpecies P.N (X.φ t x) (X.σ t x)

/-- **Phase flux tensor.** $(C \nabla(\mathbb P\mu))_{ik}
= \sum_j C_{ij}(\varphi, \sigma)\,\partial_k (\mathbb P\mu)_j$, evaluated at $(t, x)$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Eqs. (2.28c) and (2.35c). -/
noncomputable def phaseFlux (P : Model L M d) (X : State L M d) (t : ℝ) (x : Fin d → ℝ) :
    Fin L → Fin d → ℝ :=
  fun i k => ∑ j, P.C (X.φ t x) (X.σ t x) i j * spatialGrad (projChemPot X t) x j k

/-- **Species flux tensor.** $(D \nabla N_{,\sigma})_{mk}
= \sum_l D_{ml}(\varphi, \sigma)\,\partial_k (N_{,\sigma})_l$, evaluated at $(t, x)$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Eqs. (2.28c) and (2.35e). -/
noncomputable def speciesFlux (P : Model L M d) (X : State L M d) (t : ℝ) (x : Fin d → ℝ) :
    Fin M → Fin d → ℝ :=
  fun m k => ∑ l, P.D (X.φ t x) (X.σ t x) m l * spatialGrad (speciesPot P X t) x l k

/-- **Smooth solution of the multiphase Cahn–Hilliard–Darcy system.** On a time set $I$ and a
spatial set $\Omega$: the fields $v_k$, $p$, $\varphi_i$, $\mu_i$ and $\sigma_m$ are
`ContDiff ℝ ∞` as functions of $(t, x) \in \mathbb R \times \mathbb R^d$, and for $t \in I$ and
$x \in \Omega$,

* $\sum_i \varphi_i = 1$;
* $\operatorname{div} v = \sum_i U_i(\varphi, \sigma)$;
* $v_k = -K \partial_k p +
  K \sum_i \partial_k \varphi_i\,(\mu_i - (N_{,\varphi})_i(\varphi, \sigma))$;
* $\partial_t \varphi_i + \sum_k \partial_k(\varphi_i v_k)
  = \sum_k \partial_k (C \nabla(\mathbb P\mu))_{ik} + U_i(\varphi, \sigma)$;
* $\mu_i = B (a_{,\varphi})_i(\varphi, \nabla\varphi) -
  B \sum_k \partial_k (a_{,\nabla\varphi})_{ik}(\varphi, \nabla\varphi) +
  A\,\partial_i \Psi(\varphi) + (N_{,\varphi})_i(\varphi, \sigma)$;
* $\partial_t \sigma_m + \sum_k \partial_k(\sigma_m v_k)
  = \sum_k \partial_k (D \nabla N_{,\sigma})_{mk} + S_m(\varphi, \sigma)$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Eqs. (2.2) and (2.35a)–(2.35e). -/
structure IsSmoothSolution (P : Model L M d) (X : State L M d) (I : Set ℝ)
    (Ω : Set (Fin d → ℝ)) : Prop where
  contDiff_v : ∀ k, ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) => X.v q.1 q.2 k
  contDiff_p : ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) => X.p q.1 q.2
  contDiff_φ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) => X.φ q.1 q.2 i
  contDiff_μ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) => X.μ q.1 q.2 i
  contDiff_σ : ∀ m, ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) => X.σ q.1 q.2 m
  sum_φ : ∀ t ∈ I, ∀ x ∈ Ω, ∑ i, X.φ t x i = 1
  div_v : ∀ t ∈ I, ∀ x ∈ Ω, spatialDiv (X.v t) x = ∑ i, P.U (X.φ t x) (X.σ t x) i
  darcy : ∀ t ∈ I, ∀ x ∈ Ω, ∀ k, X.v t x k = -P.K * partialDeriv (X.p t) k x +
    P.K * ∑ i, spatialGrad (X.φ t) x i k * (X.μ t x i - chemPhase P.N (X.φ t x) (X.σ t x) i)
  phase_eq : ∀ t ∈ I, ∀ x ∈ Ω, ∀ i,
    timeDeriv X.φ t x i + spatialDiv (fun y k => X.φ t y i * X.v t y k) x =
      spatialDiv (fun y k => phaseFlux P X t y i k) x + P.U (X.φ t x) (X.σ t x) i
  chemPot_eq : ∀ t ∈ I, ∀ x ∈ Ω, ∀ i,
    X.μ t x i = P.B * gradEnergyPhase P.a (X.φ t x) (spatialGrad (X.φ t) x) i -
      P.B * spatialDiv (fun y k => gradEnergyGrad P.a (X.φ t y) (spatialGrad (X.φ t) y) i k) x +
      P.A * partialDeriv P.Ψ i (X.φ t x) + chemPhase P.N (X.φ t x) (X.σ t x) i
  species_eq : ∀ t ∈ I, ∀ x ∈ Ω, ∀ m,
    timeDeriv X.σ t x m + spatialDiv (fun y k => X.σ t y m * X.v t y k) x =
      spatialDiv (fun y k => speciesFlux P X t y m k) x + P.S (X.φ t x) (X.σ t x) m

/-! ### Free energy and the terms of its balance -/

/-- **Free-energy density.** $e(t, x) = A\,\Psi(\varphi) + B\,a(\varphi, \nabla\varphi)
+ N(\varphi, \sigma)$, with every field evaluated at $(t, x)$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Eq. (2.18). -/
noncomputable def energyDensity (P : Model L M d) (X : State L M d) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  P.A * P.Ψ (X.φ t x) + P.B * P.a (X.φ t x) (spatialGrad (X.φ t) x) + P.N (X.φ t x) (X.σ t x)

/-- **Ginzburg–Landau free energy.** $\mathcal E(t) = \int_\Omega e(t, x)\,dx$ for the
free-energy density `energyDensity`, a Bochner integral for Lebesgue measure on $\mathbb R^d$
($0$ when the density is not integrable on $\Omega$).

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Eq. (2.18). -/
noncomputable def freeEnergy (P : Model L M d) (X : State L M d) (Ω : Set (Fin d → ℝ)) (t : ℝ) :
    ℝ :=
  ∫ x in Ω, energyDensity P X t x

/-- **Dissipation density.** $C \nabla(\mathbb P\mu) : \nabla(\mathbb P\mu)
+ D \nabla N_{,\sigma} : \nabla N_{,\sigma} + |v|^2 / K$ at $(t, x)$, that is
$\sum_{i,k} (C\nabla(\mathbb P\mu))_{ik}\,\partial_k(\mathbb P\mu)_i
+ \sum_{m,k} (D \nabla N_{,\sigma})_{mk}\,\partial_k (N_{,\sigma})_m + \sum_k v_k^2 / K$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Theorem 2.1. -/
noncomputable def dissipation (P : Model L M d) (X : State L M d) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  (∑ i, ∑ k, phaseFlux P X t x i k * spatialGrad (projChemPot X t) x i k) +
    (∑ m, ∑ k, speciesFlux P X t x m k * spatialGrad (speciesPot P X t) x m k) +
    (∑ k, X.v t x k ^ 2) / P.K

/-- **Power of the source terms.** $S(\varphi, \sigma) \cdot N_{,\sigma}
+ U(\varphi, \sigma) \cdot \mathbb P\mu$ at $(t, x)$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Theorem 2.1 and Eqs. (2.36) and (2.39). -/
noncomputable def sourcePower (P : Model L M d) (X : State L M d) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  (∑ m, P.S (X.φ t x) (X.σ t x) m * speciesPot P X t x m) +
    ∑ i, P.U (X.φ t x) (X.σ t x) i * projChemPot X t x i

/-- **Power of the volume change.** $(\mathbf 1 \cdot U(\varphi, \sigma))\,
(\varphi \cdot \mathbb P\mu + \sigma \cdot N_{,\sigma} - N(\varphi, \sigma) - p)$ at $(t, x)$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Theorem 2.1. -/
noncomputable def volumeChangePower (P : Model L M d) (X : State L M d) (t : ℝ) (x : Fin d → ℝ) :
    ℝ :=
  (∑ i, P.U (X.φ t x) (X.σ t x) i) *
    ((∑ i, X.φ t x i * projChemPot X t x i) + (∑ m, X.σ t x m * speciesPot P X t x m) -
      P.N (X.φ t x) (X.σ t x) - X.p t x)

/-- **Energy flux.** The vector field with components
$F_k = \sum_i (C\nabla(\mathbb P\mu))_{ik} (\mathbb P\mu)_i
+ B \sum_i (\mathbb P a_{,\nabla\varphi})_{ik}\,\partial_t\varphi_i
+ \sum_m (D \nabla N_{,\sigma})_{mk} (N_{,\sigma})_m - (N(\varphi, \sigma) + p)\,v_k$
at $(t, x)$, where $\mathbb P a_{,\nabla\varphi}$ applies `tangentProj` to each column
$k$ of $a_{,\nabla\varphi}(\varphi, \nabla\varphi)$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, the boundary integrands of Theorem 2.1 and Eqs. (2.36), (2.38)–(2.40). -/
noncomputable def energyFlux (P : Model L M d) (X : State L M d) (t : ℝ) (x : Fin d → ℝ) :
    Fin d → ℝ :=
  fun k => (∑ i, phaseFlux P X t x i k * projChemPot X t x i) +
    P.B * (∑ i, tangentProj
      (fun j => gradEnergyGrad P.a (X.φ t x) (spatialGrad (X.φ t) x) j k) i *
        timeDeriv X.φ t x i) +
    (∑ m, speciesFlux P X t x m k * speciesPot P X t x m) -
    (P.N (X.φ t x) (X.σ t x) + X.p t x) * X.v t x k

/-- **Nonnegative dissipation.** For model data whose mobility tensors are positive
semidefinite, $\sum_{i,j} C_{ij}(u, s)\,\xi_j \xi_i \ge 0$ for all $u$, $s$ and
$\xi \in \mathbb R^L$, and $\sum_{m,l} D_{ml}(u, s)\,\eta_l \eta_m \ge 0$ for all $u$, $s$ and
$\eta \in \mathbb R^M$, the dissipation density `dissipation` of every state is nonnegative at
every $(t, x)$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Theorem 2.1 and Remark 2.1. -/
theorem dissipation_nonneg (P : Model L M d) (X : State L M d)
    (hC : ∀ u s (ξ : Fin L → ℝ), 0 ≤ ∑ i, ∑ j, P.C u s i j * ξ j * ξ i)
    (hD : ∀ u s (η : Fin M → ℝ), 0 ≤ ∑ m, ∑ l, P.D u s m l * η l * η m)
    (t : ℝ) (x : Fin d → ℝ) : 0 ≤ dissipation P X t x := by
  have h1 : 0 ≤ ∑ i, ∑ k, phaseFlux P X t x i k * spatialGrad (projChemPot X t) x i k := by
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun k _ => ?_
    simpa [phaseFlux, Finset.sum_mul] using
      hC (X.φ t x) (X.σ t x) (fun j => spatialGrad (projChemPot X t) x j k)
  have h2 : 0 ≤ ∑ m, ∑ k, speciesFlux P X t x m k * spatialGrad (speciesPot P X t) x m k := by
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun k _ => ?_
    simpa [speciesFlux, Finset.sum_mul] using
      hD (X.φ t x) (X.σ t x) (fun l => spatialGrad (speciesPot P X t) x l k)
  have h3 : 0 ≤ (∑ k, X.v t x k ^ 2) / P.K :=
    div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) P.K_pos.le
  unfold dissipation
  linarith

/-! ### The mobility tensor built from bare mobilities -/

/-- **Mobility tensor of bare mobilities.** For bare mobilities $m_1, \dots, m_L$ and
$u \in \mathbb R^L$, $C_{ij}(u) = m_i(u_i)\big(\delta_{ij} - m_j(u_j) / \sum_k m_k(u_k)\big)$;
with Lean's $x / 0 = 0$ this is the diagonal matrix $\operatorname{diag}(m_i(u_i))$ when
$\sum_k m_k(u_k) = 0$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Eq. (2.43). -/
noncomputable def bareMobilityTensor (m : Fin L → ℝ → ℝ) (u : Fin L → ℝ) :
    Matrix (Fin L) (Fin L) ℝ :=
  fun i j => m i (u i) * ((if i = j then 1 else 0) - m j (u j) / ∑ k, m k (u k))

/-- **Columns of the bare-mobility tensor sum to zero.** For bare mobilities $m_1, \dots, m_L$
and $u \in \mathbb R^L$ with $\sum_k m_k(u_k) \ne 0$, every column of the tensor (2.43) sums to
zero: $\sum_i C_{ij}(u) = 0$, the compatibility condition (2.29).

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 2.6, Eqs. (2.29) and (2.43). -/
theorem sum_bareMobilityTensor (m : Fin L → ℝ → ℝ) (u : Fin L → ℝ)
    (hm : ∑ k, m k (u k) ≠ 0) (j : Fin L) : ∑ i, bareMobilityTensor m u i j = 0 := by
  simp only [bareMobilityTensor, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_mul, mul_div_assoc', mul_comm, mul_div_assoc, div_self hm, mul_one, sub_self]

private theorem sum_bareMobility_quad (m : Fin L → ℝ → ℝ) (u ζ : Fin L → ℝ) :
    ∑ i, ∑ j, bareMobilityTensor m u i j * ζ j * ζ i =
      (∑ i, m i (u i) * ζ i ^ 2) -
        (∑ i, m i (u i) * ζ i) ^ 2 / ∑ k, m k (u k) := by
  have hrow : ∀ i, ∑ j, bareMobilityTensor m u i j * ζ j * ζ i =
      m i (u i) * ζ i ^ 2 -
        (m i (u i) * ζ i) * (∑ j, m j (u j) * ζ j) / ∑ k, m k (u k) := by
    intro i
    have : ∀ j, bareMobilityTensor m u i j * ζ j * ζ i =
        (if i = j then m i (u i) * ζ i ^ 2 else 0) -
          (m i (u i) * ζ i) * (m j (u j) * ζ j) / ∑ k, m k (u k) := by
      intro j
      simp only [bareMobilityTensor]
      split_ifs with h
      · subst h; ring
      · ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte, ← Finset.sum_div, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, sq]

/-- **Quadratic form of the bare-mobility tensor.** For bare mobilities $m_1, \dots, m_L$ and
$u \in \mathbb R^L$ with $\sum_k m_k(u_k) \ne 0$, and every $\zeta \in \mathbb R^L$,
$\sum_{i,j} C_{ij}(u)\,\zeta_j \zeta_i = \frac{\sum_{i,j} m_i(u_i)\,m_j(u_j)\,
(\zeta_i - \zeta_j)^2}{2 \sum_k m_k(u_k)}$, where the double sum in the numerator counts each
unordered pair $i \ne j$ twice.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 2.6, the computation after Eq. (2.43). -/
theorem quadForm_bareMobilityTensor (m : Fin L → ℝ → ℝ) (u : Fin L → ℝ)
    (hm : ∑ k, m k (u k) ≠ 0) (ζ : Fin L → ℝ) :
    ∑ i, ∑ j, bareMobilityTensor m u i j * ζ j * ζ i =
      (∑ i, ∑ j, m i (u i) * m j (u j) * (ζ i - ζ j) ^ 2) / (2 * ∑ k, m k (u k)) := by
  rw [sum_bareMobility_quad]
  have hexp : ∑ i, ∑ j, m i (u i) * m j (u j) * (ζ i - ζ j) ^ 2 =
      2 * (∑ k, m k (u k)) * (∑ i, m i (u i) * ζ i ^ 2) - 2 * (∑ i, m i (u i) * ζ i) ^ 2 := by
    have : ∀ i j, m i (u i) * m j (u j) * (ζ i - ζ j) ^ 2 =
        (m i (u i) * ζ i ^ 2) * m j (u j) + m i (u i) * (m j (u j) * ζ j ^ 2) -
          2 * ((m i (u i) * ζ i) * (m j (u j) * ζ j)) := by
      intro i j; ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  rw [hexp]
  field_simp

/-- **The bare-mobility tensor is positive semidefinite.** For nonnegative bare mobilities,
$m_i(u_i) \ge 0$ for every $i$, with $\sum_k m_k(u_k) > 0$, and every $\zeta \in \mathbb R^L$,
$\sum_{i,j} C_{ij}(u)\,\zeta_j \zeta_i \ge 0$ for the tensor (2.43).

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Section 2.6, the computation after Eq. (2.43). -/
theorem quadForm_bareMobilityTensor_nonneg (m : Fin L → ℝ → ℝ) (u : Fin L → ℝ)
    (hm0 : ∀ i, 0 ≤ m i (u i)) (hm : 0 < ∑ k, m k (u k)) (ζ : Fin L → ℝ) :
    0 ≤ ∑ i, ∑ j, bareMobilityTensor m u i j * ζ j * ζ i := by
  rw [quadForm_bareMobilityTensor m u hm.ne' ζ]
  refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    (by positivity)
  exact mul_nonneg (mul_nonneg (hm0 i) (hm0 j)) (sq_nonneg _)

end Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy
