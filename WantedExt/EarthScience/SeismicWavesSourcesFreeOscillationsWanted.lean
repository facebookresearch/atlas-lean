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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Seismic waves, sources and free oscillations

Formal target statements for Love-wave dispersion, the Burridge–Knopoff
representation theorem, the Backus–Mulcahy moment tensor, Knott–Zoeppritz
reflection and transmission, Lamb's problem by the Cagniard–de Hoop method,
and the rotational and elliptical splitting of normal modes.

Green's-tensor statements are posed in the Laplace domain (`s > 0`), where the
Green's tensor is a function rather than a distribution; by uniqueness of the
Laplace transform (Lerch) they are equivalent to the time-domain convolution
formulas of the sources for causal fields of exponential order.
-/

set_option autoImplicit false

open Filter Set MeasureTheory

namespace WantedExt.EarthScience.SeismicWavesSourcesFreeOscillationsWanted

noncomputable section

/-! ## Love waves -/

-- Love wave profile. The pair $(U_1, U_2)$, with $U_1$ on $[0, H]$ and $U_2$
-- on $[H, \infty)$, is the depth profile of a Love wave
-- $u_y = U(z) e^{i(kx - \omega t)}$ with $k, \omega > 0$:
-- $\mu_j U'' = (\mu_j k^2 - \rho_j \omega^2) U$ in each region, $U'(0) = 0$, $U$ and
-- $\mu U'$ are continuous at $H$, $U \to 0$ at depth, and $U \not\equiv 0$.
private def IsLoveWave (ρ₁ μ₁ ρ₂ μ₂ H k ω : ℝ) (U₁ U₂ : ℝ → ℝ) : Prop :=
  0 < k ∧ 0 < ω ∧ ContDiff ℝ 2 U₁ ∧ ContDiff ℝ 2 U₂ ∧
  (∀ z ∈ Icc 0 H, μ₁ * deriv (deriv U₁) z = (μ₁ * k ^ 2 - ρ₁ * ω ^ 2) * U₁ z) ∧
  (∀ z ∈ Ici H, μ₂ * deriv (deriv U₂) z = (μ₂ * k ^ 2 - ρ₂ * ω ^ 2) * U₂ z) ∧
  deriv U₁ 0 = 0 ∧ U₁ H = U₂ H ∧ μ₁ * deriv U₁ H = μ₂ * deriv U₂ H ∧
  Tendsto U₂ atTop (nhds 0) ∧ ∃ z ∈ Icc 0 H, U₁ z ≠ 0

-- Love dispersion relation. $\tan(\omega H \eta_1) = \mu_2 \eta_2/(\mu_1 \eta_1)$
-- with $\eta_1 = \sqrt{\beta_1^{-2} - c^{-2}}$ and $\eta_2 = \sqrt{c^{-2} - \beta_2^{-2}}$.
private def loveDispersion (μ₁ μ₂ β₁ β₂ H ω c : ℝ) : Prop :=
  Real.tan (ω * H * Real.sqrt (1 / β₁ ^ 2 - 1 / c ^ 2)) =
    μ₂ * Real.sqrt (1 / c ^ 2 - 1 / β₂ ^ 2) / (μ₁ * Real.sqrt (1 / β₁ ^ 2 - 1 / c ^ 2))

/-- **Love surface-wave existence and dispersion.**
Consider a layer $0 \le z \le H$ (density $\rho_1$, shear modulus $\mu_1$) over a half-space
$z \ge H$ (density $\rho_2$, shear modulus $\mu_2$), with $\rho_1, \mu_1, \rho_2, \mu_2, H > 0$, and
let $\beta_j = \sqrt{\mu_j/\rho_j}$. A Love wave with wavenumber $k$ and frequency $\omega$ is a
displacement $u_y = U(z) e^{i(kx - \omega t)}$ with $k, \omega > 0$ whose depth profile consists of
$C^2$ functions $U_1$ (used on $[0, H]$) and $U_2$ (used on $[H, \infty)$) such that
$\mu_1 U_1'' = (\mu_1 k^2 - \rho_1 \omega^2) U_1$ on $[0, H]$,
$\mu_2 U_2'' = (\mu_2 k^2 - \rho_2 \omega^2) U_2$ on $[H, \infty)$, $U_1'(0) = 0$ (free surface),
$U_1(H) = U_2(H)$ and $\mu_1 U_1'(H) = \mu_2 U_2'(H)$ (welded interface), $U_2(z) \to 0$ as
$z \to \infty$, and $U_1$ is not identically zero on $[0, H]$. Its phase speed is $c = \omega/k$.
For $c \in (\beta_1, \beta_2)$ let $\eta_1 = \sqrt{\beta_1^{-2} - c^{-2}}$ and
$\eta_2 = \sqrt{c^{-2} - \beta_2^{-2}}$; the dispersion relation for $(\omega, c)$ is
$\tan(\omega H \eta_1) = \mu_2 \eta_2/(\mu_1 \eta_1)$. Let
$\eta_{\max} = \sqrt{\beta_1^{-2} - \beta_2^{-2}}$ and $\omega_n = n\pi/(H \eta_{\max})$. Then:
(1) Love waves exist iff $\beta_1 < \beta_2$, and every Love wave has $\beta_1 < c < \beta_2$;
(2) for $k, \omega > 0$ with $c = \omega/k \in (\beta_1, \beta_2)$, a Love wave with $(k, \omega)$
exists iff the dispersion relation holds, and every such wave has, for some $A \ne 0$,
$U_1(z) = A \cos(\omega \eta_1 z)$ on $[0, H]$ and
$U_2(z) = A \cos(\omega \eta_1 H) e^{-\omega \eta_2 (z - H)}$ on $[H, \infty)$; (3) if
$\beta_1 < \beta_2$, then for each $\omega > 0$ the dispersion relation has exactly
$\lceil \omega H \eta_{\max}/\pi \rceil$ roots $c \in (\beta_1, \beta_2)$, and there are branches
$c_n(\omega)$, $n = 0, 1, 2, \dots$, such that: for $\omega > \omega_n$, $c_n(\omega)$ is a root in
$(\beta_1, \beta_2)$ with $n\pi < \omega H \eta_1 < n\pi + \pi/2$ and is the only root in
$(\beta_1, \beta_2)$ in that window; for $0 < \omega \le \omega_n$ no root in $(\beta_1, \beta_2)$
has $\omega H \eta_1 > n\pi$; $c_n(\omega) < c_{n+1}(\omega)$ for $\omega > \omega_{n+1}$;
$c_n(\omega) \to \beta_2$ as $\omega \downarrow \omega_n$; and $c_n(\omega) \to \beta_1$ as
$\omega \to \infty$.

Sources:
- A. E. H. Love, *Some Problems of Geodynamics*, Cambridge University Press (1911), Chapter XI, for
  items 1 and 2 (not read; unverified).
- K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002),
  §7.1, pp. 249–261, for items 1 to 3 (not read; unverified). -/
public theorem_wanted love_surface_wave_dispersion_theorem
    (ρ₁ μ₁ ρ₂ μ₂ H : ℝ) (hρ₁ : 0 < ρ₁) (hμ₁ : 0 < μ₁) (hρ₂ : 0 < ρ₂) (hμ₂ : 0 < μ₂)
    (hH : 0 < H) :
    let β₁ := Real.sqrt (μ₁ / ρ₁)
    let β₂ := Real.sqrt (μ₂ / ρ₂)
    let ηmax := Real.sqrt (1 / β₁ ^ 2 - 1 / β₂ ^ 2)
    ((∃ k ω U₁ U₂, IsLoveWave ρ₁ μ₁ ρ₂ μ₂ H k ω U₁ U₂) ↔ β₁ < β₂) ∧
    (∀ k ω U₁ U₂, IsLoveWave ρ₁ μ₁ ρ₂ μ₂ H k ω U₁ U₂ → β₁ < ω / k ∧ ω / k < β₂) ∧
    (∀ k ω : ℝ, 0 < k → 0 < ω → ω / k ∈ Ioo β₁ β₂ →
      let c := ω / k
      let η₁ := Real.sqrt (1 / β₁ ^ 2 - 1 / c ^ 2)
      let η₂ := Real.sqrt (1 / c ^ 2 - 1 / β₂ ^ 2)
      ((∃ U₁ U₂, IsLoveWave ρ₁ μ₁ ρ₂ μ₂ H k ω U₁ U₂) ↔ loveDispersion μ₁ μ₂ β₁ β₂ H ω c) ∧
      ∀ U₁ U₂, IsLoveWave ρ₁ μ₁ ρ₂ μ₂ H k ω U₁ U₂ → ∃ A : ℝ, A ≠ 0 ∧
        (∀ z ∈ Icc 0 H, U₁ z = A * Real.cos (ω * η₁ * z)) ∧
        ∀ z ∈ Ici H, U₂ z = A * Real.cos (ω * η₁ * H) * Real.exp (-(ω * η₂ * (z - H)))) ∧
    (β₁ < β₂ →
      (∀ ω : ℝ, 0 < ω →
        Set.ncard {c : ℝ | c ∈ Ioo β₁ β₂ ∧ loveDispersion μ₁ μ₂ β₁ β₂ H ω c} =
          ⌈ω * H * ηmax / Real.pi⌉₊) ∧
      ∃ cn : ℕ → ℝ → ℝ, ∀ n : ℕ,
        (∀ ω : ℝ, 0 < ω → n * Real.pi / (H * ηmax) < ω →
          cn n ω ∈ Ioo β₁ β₂ ∧ loveDispersion μ₁ μ₂ β₁ β₂ H ω (cn n ω) ∧
          n * Real.pi < ω * H * Real.sqrt (1 / β₁ ^ 2 - 1 / cn n ω ^ 2) ∧
          ω * H * Real.sqrt (1 / β₁ ^ 2 - 1 / cn n ω ^ 2) < n * Real.pi + Real.pi / 2 ∧
          ∀ c ∈ Ioo β₁ β₂, loveDispersion μ₁ μ₂ β₁ β₂ H ω c →
            n * Real.pi < ω * H * Real.sqrt (1 / β₁ ^ 2 - 1 / c ^ 2) →
            ω * H * Real.sqrt (1 / β₁ ^ 2 - 1 / c ^ 2) < n * Real.pi + Real.pi / 2 →
            c = cn n ω) ∧
        (∀ ω : ℝ, 0 < ω → ω ≤ n * Real.pi / (H * ηmax) → ∀ c ∈ Ioo β₁ β₂,
          loveDispersion μ₁ μ₂ β₁ β₂ H ω c →
          ¬ (n * Real.pi < ω * H * Real.sqrt (1 / β₁ ^ 2 - 1 / c ^ 2))) ∧
        (∀ ω : ℝ, 0 < ω → (n + 1) * Real.pi / (H * ηmax) < ω → cn n ω < cn (n + 1) ω) ∧
        Tendsto (cn n) (nhdsWithin (n * Real.pi / (H * ηmax))
          (Ioi (n * Real.pi / (H * ηmax)))) (nhds β₂) ∧
        Tendsto (cn n) atTop (nhds β₁))

/-! ## Elastodynamics in the Laplace domain -/

-- Partial derivative. The partial derivative $\partial_j f(x)$ of a function
-- $f$ on $\mathbb{R}^3$, with values in a real normed space, with respect to the
-- $j$-th coordinate.
private def pd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (Fin 3 → ℝ) → F) (j : Fin 3) (x : Fin 3 → ℝ) : F :=
  deriv (fun s => f (Function.update x j s)) (x j)

-- Euclidean norm. The norm $|x| = \sqrt{\sum_i x_i^2}$ on $\mathbb{R}^3$.
private def eucNorm (x : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

-- Cross product. The vector product $a \times b$ in $\mathbb{R}^3$.
private def cross (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

-- Elastic tensor. A stiffness field with the symmetries
-- $c_{ijkl} = c_{jikl} = c_{klij}$ that is positive definite:
-- $c_{ijkl} e_{ij} e_{kl} > 0$ for every nonzero symmetric $e$, at every point.
private def IsElasticTensor (c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ) : Prop :=
  (∀ i j k l x, c i j k l x = c j i k l x ∧ c i j k l x = c k l i j x) ∧
  ∀ x (e : Fin 3 → Fin 3 → ℝ), (∀ i j, e i j = e j i) → e ≠ 0 →
    0 < ∑ i, ∑ j, ∑ k, ∑ l, c i j k l x * e i j * e k l

-- Laplace-domain elastodynamic operator.
-- $(L_s w)_i = \rho s^2 w_i - \partial_j (c_{ijkl} \partial_l w_k)$.
private def elasticOp (ρ : (Fin 3 → ℝ) → ℝ) (c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (s : ℝ) (w : Fin 3 → (Fin 3 → ℝ) → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  ρ x * s ^ 2 * w i x -
    ∑ j, ∑ k, ∑ l, pd (fun y => c i j k l y * pd (w k) l y) j x

-- Traction. $T_i(w, n) = c_{ijkl} n_j \partial_l w_k$.
private def traction (c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (w : Fin 3 → (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  ∑ j, ∑ k, ∑ l, c i j k l x * n j * pd (w k) l x

-- Boundary measure and normal. The pair $(dS, n)$ is the surface measure and
-- outward unit normal of $\partial V$: $dS$ is carried by $\partial V$, $|n| = 1$
-- almost everywhere for $dS$, and the divergence theorem
-- $\int_V \partial_i F_i = \int F_i n_i \, dS$ holds for every compactly supported
-- $C^1$ field $F$.
private def IsBoundaryData (V : Set (Fin 3 → ℝ)) (dS : Measure (Fin 3 → ℝ))
    (n : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  dS (frontier V)ᶜ = 0 ∧ (∀ᵐ x ∂dS, eucNorm (n x) = 1) ∧
  ∀ F : Fin 3 → (Fin 3 → ℝ) → ℝ, (∀ i, ContDiff ℝ 1 (F i)) → (∀ i, HasCompactSupport (F i)) →
    ∫ x in V, ∑ i, pd (F i) i x = ∫ x, ∑ i, F i x * n x i ∂dS

-- Homogeneous boundary conditions. Either rigid ($w = 0$) or
-- traction-free.
private inductive BoundaryKind
  | rigid
  | tractionFree

-- Boundary condition. The field $w$ satisfies the chosen homogeneous
-- boundary condition (rigid or traction-free) on $\partial V$.
private def SatisfiesBC (bc : BoundaryKind) (V : Set (Fin 3 → ℝ))
    (c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (n : (Fin 3 → ℝ) → Fin 3 → ℝ) (w : Fin 3 → (Fin 3 → ℝ) → ℝ) : Prop :=
  match bc with
  | .rigid => ∀ x ∈ frontier V, ∀ i, w i x = 0
  | .tractionFree => ∀ x ∈ frontier V, ∀ i, traction c w (n x) i x = 0

-- Twice differentiable near a set. The function $w$ is $C^2$ on an open
-- neighbourhood of $A$.
private def C2Near (w : (Fin 3 → ℝ) → ℝ) (A : Set (Fin 3 → ℝ)) : Prop :=
  ∃ U, IsOpen U ∧ A ⊆ U ∧ ContDiffOn ℝ 2 w U

-- Laplace-domain Green's tensor. The Green's tensor at $s > 0$ with the given
-- boundary condition: $K_{in}(y, x)$ is the $i$-th displacement at $y$ due to a unit
-- force along $e_n$ at $x \in V$. For each source it is integrable on $V$, $C^2$ up
-- to $\partial V$ away from $x$, satisfies the boundary condition, and solves
-- $L_s K = \delta_x e_n$ weakly: $\int_V K_{in}(\cdot, x) (L_s \varphi)_i = \varphi_n(x)$
-- for compactly supported $C^2$ fields $\varphi$ in $V$.
private def IsLaplaceGreenTensor (V : Set (Fin 3 → ℝ)) (ρ : (Fin 3 → ℝ) → ℝ)
    (c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ) (n : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (bc : BoundaryKind) (s : ℝ)
    (K : Fin 3 → Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ x ∈ V, ∀ m : Fin 3,
    (∀ i, IntegrableOn (fun y => K i m y x) V) ∧
    (∀ i, C2Near (fun y => K i m y x) (closure V \ {x})) ∧
    SatisfiesBC bc V c n (fun i y => K i m y x) ∧
    ∀ φ : Fin 3 → (Fin 3 → ℝ) → ℝ, (∀ i, ContDiff ℝ 2 (φ i)) →
      (∀ i, HasCompactSupport (φ i)) → (∀ i, tsupport (φ i) ⊆ V) →
      ∫ y in V, ∑ i, K i m y x * elasticOp ρ c s φ i y = φ m x

-- Fault patch. A $C^1$ parametrized patch $\xi = \varphi(\sigma)$,
-- $\sigma \in D \subseteq \mathbb{R}^2$, with non-vanishing area vector
-- $\partial_1 \varphi \times \partial_2 \varphi$ and closure inside $V$.
private structure FaultPatch (V : Set (Fin 3 → ℝ)) where
  D : Set (Fin 2 → ℝ)
  φ : (Fin 2 → ℝ) → Fin 3 → ℝ
  open_D : IsOpen D
  bdd_D : Bornology.IsBounded D
  smooth : ContDiff ℝ 1 φ
  inj : InjOn φ (closure D)
  sub : φ '' closure D ⊆ V
  nondeg : ∀ σ ∈ closure D, cross (fun i => fderiv ℝ φ σ (Pi.single 0 1) i)
    (fun i => fderiv ℝ φ σ (Pi.single 1 1) i) ≠ 0

-- Area vector. The vector $\partial_1 \varphi \times \partial_2 \varphi$ of a
-- fault patch.
private def FaultPatch.areaVec {V : Set (Fin 3 → ℝ)} (P : FaultPatch V) (σ : Fin 2 → ℝ) :
    Fin 3 → ℝ :=
  cross (fun i => fderiv ℝ P.φ σ (Pi.single 0 1) i) (fun i => fderiv ℝ P.φ σ (Pi.single 1 1) i)

-- Fault normal. The unit normal
-- $\nu = (\partial_1 \varphi \times \partial_2 \varphi)
-- / |\partial_1 \varphi \times \partial_2 \varphi|$,
-- pointing from the $-$ side to the $+$ side.
private def FaultPatch.normal {V : Set (Fin 3 → ℝ)} (P : FaultPatch V) (σ : Fin 2 → ℝ) :
    Fin 3 → ℝ :=
  fun i => P.areaVec σ i / eucNorm (P.areaVec σ)

-- Isotropic elastic tensor.
-- $\lambda \delta_{ij} \delta_{kl} + \mu (\delta_{ik} \delta_{jl} + \delta_{il} \delta_{jk})$.
private def isotropicTensor (lam μ : ℝ) (i j k l : Fin 3) : ℝ :=
  lam * (if i = j then 1 else 0) * (if k = l then 1 else 0) +
    μ * ((if i = k then 1 else 0) * (if j = l then 1 else 0) +
      (if i = l then 1 else 0) * (if j = k then 1 else 0))

/-- **Burridge–Knopoff elastodynamic representation theorem in the Laplace domain.**
Let $V \subseteq \mathbb{R}^3$ be open and bounded, with boundary data $(dS, n)$: a measure $dS$
carried by $\partial V$ and a field $n$ with $|n| = 1$ almost everywhere for $dS$, such that $\int_V
\partial_i F_i \, dx = \int F_i n_i \, dS$ for every vector field $F$ with compactly supported $C^1$
components. Let the density $\rho$ be $C^2$ on an open neighbourhood of $\bar V$ and positive on
$\bar V$, and let $c_{ijkl}(x)$ be an elastic tensor: $c_{ijkl} = c_{jikl} = c_{klij}$ and
$\sum_{i,j,k,l} c_{ijkl}(x) e_{ij} e_{kl} > 0$ for every nonzero symmetric matrix $e$, at every
point $x$, with each $c_{ijkl}$ of class $C^2$ on an open neighbourhood of $\bar V$. Repeated
indices are summed. For $s > 0$ the Laplace-domain operator is $(L_s w)_i = \rho s^2 w_i -
\partial_j(c_{ijkl} \partial_l w_k)$, and the traction of $w$ across a plane with unit normal $n$ is
$T_i(w, n) = c_{ijkl} n_j \partial_l w_k$. A boundary condition is fixed: either rigid ($w = 0$ on
$\partial V$) or traction-free ($T(w, n) = 0$ on $\partial V$). A Green's tensor at $s$ is a
function $K_{im}(y, x)$, the $i$-th displacement at $y$ due to a unit force along $e_m$ at $x$, such
that for each $x \in V$ and each $m$: every $K_{im}(\cdot, x)$ is integrable on $V$ and $C^2$ on an
open neighbourhood of $\bar V \setminus \{x\}$; the field $K_{\cdot m}(\cdot, x)$ satisfies the
boundary condition; and $\int_V K_{im}(y, x) (L_s \varphi)_i(y) \, dy = \varphi_m(x)$ for every
vector field $\varphi$ with compactly supported $C^2$ components whose supports lie in $V$ (so $L_s
K = \delta_x e_m$ weakly). For such a Green's tensor $K$:
1. (Betti) every field $w$ with components $C^2$ on an open neighbourhood of $\bar V$ and $L_s w =
   f$ in $V$, for an $f$ continuous on $\bar V$, satisfies, for $x \in V$, $w_m(x) = \int_V f_i(y)
   K_{im}(y, x) \, dy + \int [K_{im}(y, x) T_i(w, n)(y) - w_i(y) c_{ijkl}(y) n_j(y) \partial_{y_l}
   K_{km}(y, x)] \, dS(y)$; also $K_{im}(y, x) = K_{mi}(x, y)$ for distinct $x, y \in V$
   (reciprocity);
2. (dislocations) a fault patch is a $C^1$ map $\varphi : \mathbb{R}^2 \to \mathbb{R}^3$ with a
   bounded open set $D \subseteq \mathbb{R}^2$ such that $\varphi$ is injective on $\bar D$,
   $\varphi(\bar D) \subseteq V$ and the area vector $N = \partial_1 \varphi \times \partial_2
   \varphi$ does not vanish on $\bar D$; its surface is $\Sigma = \varphi(\bar D)$ and its unit
   normal is $\nu = N/|N|$, pointing from the $-$ side to the $+$ side. Let $w$ have components
   $C^2$ on an open neighbourhood of $\bar V \setminus \Sigma$, with $w_i^2$ integrable on $V$ and
   $(\partial_j w_i)^2$ integrable on $V \setminus \Sigma$, solve $L_s w = 0$ on $V \setminus
   \Sigma$ and satisfy the boundary condition; let it have one-sided limits $w^\pm_i(\sigma) =
   \lim_{h \to 0^\pm} w_i(\varphi(\sigma) + h\nu(\sigma))$ for $\sigma \in D$, and let its traction
   $T_i(w, \nu(\sigma))$ at $\varphi(\sigma) + h\nu(\sigma)$ have the same limit as $h \to 0^+$ and
   as $h \to 0^-$. Then, with $[w] = w^+ - w^-$, for $x \in V \setminus \Sigma$, $w_m(x) = \int_D
   [w_i](\sigma) \, c_{ijpq}(\varphi(\sigma)) \, \nu_j(\sigma) \, \partial_{\xi_q} K_{mp}(x,
   \xi)\big|_{\xi = \varphi(\sigma)} \, |N(\sigma)| \, d\sigma$, that is, $w_m(x) = \int_\Sigma
   [w_i] c_{ijpq} \nu_j \partial_{\xi_q} K_{mp}(x, \xi) \, d\Sigma(\xi)$;
3. for the isotropic tensor
   $c_{ijpq} = \lambda\delta_{ij}\delta_{pq} + \mu(\delta_{ip}\delta_{jq} + \delta_{iq}\delta_{jp})$
   (any $\lambda, \mu$) and any vectors $J$ and $\nu$, in particular for the moment density
   $m_{pq} = [u_i] \nu_j c_{ijpq}$ with $J = [u]$:
   $J_i \nu_j c_{ijpq} = \lambda (J \cdot \nu) \delta_{pq} + \mu (J_p \nu_q + J_q \nu_p)$.

Sources:
- R. Burridge and L. Knopoff, Body force equivalents for seismic dislocations, *Bulletin of the
  Seismological Society of America* 54(6A) (1964), pp. 1875–1888,
  [DOI:10.1785/bssa05406a1875](https://doi.org/10.1785/bssa05406a1875), credited for items 2 and 3,
  as presented in K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science
  Books (2002), §3.1, pp. 38–42, and §3.3, pp. 49–53 (not read; unverified).
- K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002),
  §§2.3–2.5, pp. 24–30, for item 1, and §3.1, pp. 38–42, and §3.3, pp. 49–53, for items 2 and 3
  (not read; unverified). -/
public theorem_wanted burridge_knopoff_elastodynamic_representation
    (V : Set (Fin 3 → ℝ)) (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (dS : Measure (Fin 3 → ℝ)) (n : (Fin 3 → ℝ) → Fin 3 → ℝ) (hn : IsBoundaryData V dS n)
    (ρ : (Fin 3 → ℝ) → ℝ) (c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (hρ : C2Near ρ (closure V) ∧ ∀ x ∈ closure V, 0 < ρ x)
    (hc : IsElasticTensor c ∧ ∀ i j k l, C2Near (c i j k l) (closure V))
    (bc : BoundaryKind) (s : ℝ) (hs : 0 < s)
    (K : Fin 3 → Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (hK : IsLaplaceGreenTensor V ρ c n bc s K) :
    (∀ (w f : Fin 3 → (Fin 3 → ℝ) → ℝ), (∀ i, C2Near (w i) (closure V)) →
      (∀ i, ContinuousOn (f i) (closure V)) →
      (∀ i, ∀ x ∈ V, elasticOp ρ c s w i x = f i x) →
      ∀ x ∈ V, ∀ m : Fin 3,
        w m x = (∫ y in V, ∑ i, f i y * K i m y x) +
          ∫ y, ∑ i, (K i m y x * traction c w (n y) i y -
            w i y * ∑ j, ∑ k, ∑ l, c i j k l y * n y j * pd (fun z => K k m z x) l y) ∂dS) ∧
    (∀ x ∈ V, ∀ y ∈ V, x ≠ y → ∀ i m, K i m y x = K m i x y) ∧
    (∀ (P : FaultPatch V) (w : Fin 3 → (Fin 3 → ℝ) → ℝ),
      let Sig := P.φ '' closure P.D
      (∀ i, C2Near (w i) (closure V \ Sig)) →
      (∀ i, IntegrableOn (fun y => w i y ^ 2) V) →
      (∀ i j, IntegrableOn (fun y => pd (w i) j y ^ 2) (V \ Sig)) →
      (∀ i, ∀ x ∈ V \ Sig, elasticOp ρ c s w i x = 0) →
      SatisfiesBC bc V c n w →
      ∀ wp wm : Fin 3 → (Fin 2 → ℝ) → ℝ,
      (∀ i, ∀ σ ∈ P.D,
        Tendsto (fun h : ℝ => w i (P.φ σ + h • P.normal σ)) (nhdsWithin 0 (Ioi 0))
          (nhds (wp i σ)) ∧
        Tendsto (fun h : ℝ => w i (P.φ σ + h • P.normal σ)) (nhdsWithin 0 (Iio 0))
          (nhds (wm i σ))) →
      (∀ i, ∀ σ ∈ P.D, ∃ tr : ℝ,
        Tendsto (fun h : ℝ => traction c w (P.normal σ) i (P.φ σ + h • P.normal σ))
          (nhdsWithin 0 (Ioi 0)) (nhds tr) ∧
        Tendsto (fun h : ℝ => traction c w (P.normal σ) i (P.φ σ + h • P.normal σ))
          (nhdsWithin 0 (Iio 0)) (nhds tr)) →
      ∀ x ∈ V \ Sig, ∀ m : Fin 3,
        w m x = ∫ σ in P.D, (∑ i, ∑ j, ∑ p, ∑ q, (wp i σ - wm i σ) *
          c i j p q (P.φ σ) * P.normal σ j * pd (fun ξ => K m p x ξ) q (P.φ σ)) *
            eucNorm (P.areaVec σ)) ∧
    (∀ (lam μ : ℝ) (J ν : Fin 3 → ℝ) (p q : Fin 3),
      ∑ i, ∑ j, J i * ν j * isotropicTensor lam μ i j p q =
        lam * (∑ k, J k * ν k) * (if p = q then 1 else 0) + μ * (J p * ν q + J q * ν p))

/-- **Backus–Mulcahy indigenous source and double-couple moment tensor.**
Let $V \subseteq \mathbb{R}^3$ be open and bounded, with boundary data $(dS, n)$: a measure $dS$
carried by $\partial V$ and a field $n$ with $|n| = 1$ almost everywhere for $dS$, such that $\int_V
\partial_i F_i \, dx = \int F_i n_i \, dS$ for every vector field $F$ with compactly supported $C^1$
components. Let the density $\rho$ be $C^2$ on an open neighbourhood of $\bar V$ and positive on
$\bar V$, and let $c_{ijkl}(x)$ be an elastic tensor: $c_{ijkl} = c_{jikl} = c_{klij}$ and
$\sum_{i,j,k,l} c_{ijkl}(x) e_{ij} e_{kl} > 0$ for every nonzero symmetric matrix $e$, at every
point $x$, with each $c_{ijkl}$ of class $C^2$ on an open neighbourhood of $\bar V$. Repeated
indices are summed. For $s > 0$ the Laplace-domain operator is $(L_s w)_i = \rho s^2 w_i -
\partial_j(c_{ijkl} \partial_l w_k)$, and the traction of $w$ across a plane with unit normal $n$ is
$T_i(w, n) = c_{ijkl} n_j \partial_l w_k$. A boundary condition is fixed: either rigid ($w = 0$ on
$\partial V$) or traction-free ($T(w, n) = 0$ on $\partial V$). A Green's tensor at $s$ is a
function $K_{im}(y, x)$, the $i$-th displacement at $y$ due to a unit force along $e_m$ at $x$, such
that for each $x \in V$ and each $m$: every $K_{im}(\cdot, x)$ is integrable on $V$ and $C^2$ on an
open neighbourhood of $\bar V \setminus \{x\}$; the field $K_{\cdot m}(\cdot, x)$ satisfies the
boundary condition; and $\int_V K_{im}(y, x) (L_s \varphi)_i(y) \, dy = \varphi_m(x)$ for every
vector field $\varphi$ with compactly supported $C^2$ components whose supports lie in $V$ (so $L_s
K = \delta_x e_m$ weakly). For such a Green's tensor $K$:
1. a symmetric stress glut $\Gamma$ with compactly supported $C^1$ components gives the equivalent
   force $f_i = -\partial_j \Gamma_{ij}$ with zero net force, $\int f \, dx = 0$, and zero net
   torque, $\int x \times f \, dx = 0$; and for any density $\rho_0$, displacement $u(y, t)$ ($C^2$
   in $y$) and stress $\sigma(y, t)$ ($C^1$ in $y$) with $\rho_0 \ddot u_i = \partial_j \sigma_{ij}$
   in $V$ at all times, the glut $\Gamma = \tau - \sigma$ with $\tau_{ij} = c_{ijkl} \partial_l u_k$
   gives $\rho_0 \ddot u_i - \partial_j(c_{ijkl} \partial_l u_k) = -\partial_j \Gamma_{ij}$ in $V$,
   so $u$ solves the linear elastic equation with body force $f$;
2. (Laplace domain) let $\Gamma$ be symmetric with $C^1$ components, $\ell > 0$, the closed ball
   $B = \{\xi : |\xi - \xi_0| \le \ell\}$ contained in $V$, and $\Gamma = 0$ outside $B$; if $w$ has
   components $C^2$ on an open neighbourhood of $\bar V$, satisfies the boundary condition and
   solves $L_s w = -\partial_j \Gamma_{ij}$ in $V$, then for $x \in V$ with $|x - \xi_0| > \ell$,
   $w_m(x) = \int \Gamma_{pq}(\xi) \, \partial_{\xi_q} K_{mp}(x, \xi) \, d\xi$, and
   $|w_m(x) - M_{pq} \partial_{\xi_q} K_{mp}(x, \xi_0)| \le \ell H \int \sum_{p,q} |\Gamma_{pq}|$,
   where $M = \int \Gamma$ and $H$ is any bound on $|\nabla_\xi \partial_{\xi_q} K_{mp}(x, \xi)|$
   over $\xi \in B$ and all $p, q$;
3. for slip $[u] = D e$ on a planar patch, with $\mu > 0$, orthogonal unit vectors $e$ (slip
   direction) and $\nu$ (normal), a measurable parameter set $P \subseteq \mathbb{R}^2$ of finite
   positive area $A$ and an integrable slip $D \ge 0$ on $P$: let $M_0 = \mu \int_P D$ and
   $M = M_0 (e \nu^\top + \nu e^\top)$. Then the isotropic moment density of a slip $D_0 e$ is
   $D_0 e_i \nu_j c_{ijpq} = \mu D_0 (e_p \nu_q + e_q \nu_p)$ for
   $c_{ijpq} = \lambda\delta_{ij}\delta_{pq} + \mu(\delta_{ip}\delta_{jq} + \delta_{iq}\delta_{jp})$
   and any $\lambda, D_0$; $\mu \int_P D \, (e_p \nu_q + e_q \nu_p) = M_{pq}$;
   $M_0 = \mu \bar D A$ with $\bar D = A^{-1} \int_P D$; $M$ is trace-free with eigenvalues
   $M_0, 0, -M_0$ on $(e + \nu)/\sqrt{2}$, $e \times \nu$, $(\nu - e)/\sqrt{2}$; and $M$ is
   symmetric under $e \leftrightarrow \nu$.

Sources:
- G. Backus and M. Mulcahy, Moment tensors and other phenomenological descriptions of seismic
  sources I. Continuous displacements, *Geophysical Journal of the Royal Astronomical Society* 46
  (1976), pp. 341–361,
  [DOI:10.1111/j.1365-246x.1976.tb04162.x](https://doi.org/10.1111/j.1365-246x.1976.tb04162.x),
  credited for indigenous sources and stress glut (items 1 and 2), as presented in F. A. Dahlen and
  J. Tromp, *Theoretical Global Seismology*, Princeton University Press (1998),
  [DOI:10.1515/9780691216157](https://doi.org/10.1515/9780691216157), Chapter 5 (Seismic Source
  Representation), pp. 146–192, and (for item 2) K. Aki and P. G. Richards, *Quantitative
  Seismology*, 2nd ed., University Science Books (2002), §3.3, pp. 49–53 (not read; unverified).
- G. Backus and M. Mulcahy, Moment tensors and other phenomenological descriptions of seismic
  sources II. Discontinuous displacements, *Geophysical Journal of the Royal Astronomical Society*
  47 (1976), pp. 301–329,
  [DOI:10.1111/j.1365-246x.1976.tb01275.x](https://doi.org/10.1111/j.1365-246x.1976.tb01275.x),
  credited for the shear-dislocation double-couple decomposition in item 3, as presented in K. Aki
  and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002),
  §3.3, pp. 49–53, Box 3.3, p. 54, and §4.5, pp. 101–113 (not read; unverified).
- K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002),
  §3.3, pp. 49–53, and Box 3.3, p. 54, for items 2 and 3, and §4.5, pp. 101–113, for the principal
  axes in item 3 (not read; unverified). -/
public theorem_wanted backus_mulcahy_double_couple_moment_tensor
    (V : Set (Fin 3 → ℝ)) (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (dS : Measure (Fin 3 → ℝ)) (n : (Fin 3 → ℝ) → Fin 3 → ℝ) (hn : IsBoundaryData V dS n)
    (ρ : (Fin 3 → ℝ) → ℝ) (c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (hρ : C2Near ρ (closure V) ∧ ∀ x ∈ closure V, 0 < ρ x)
    (hc : IsElasticTensor c ∧ ∀ i j k l, C2Near (c i j k l) (closure V))
    (bc : BoundaryKind) (s : ℝ) (hs : 0 < s)
    (K : Fin 3 → Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (hK : IsLaplaceGreenTensor V ρ c n bc s K) :
    (∀ Γ : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ, (∀ p q, Γ p q = Γ q p) →
      (∀ p q, ContDiff ℝ 1 (Γ p q)) → (∀ p q, HasCompactSupport (Γ p q)) →
      let f : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i x => -∑ j, pd (Γ i j) j x
      (∀ i, ∫ x, f i x = 0) ∧ ∀ k, ∫ x, cross x (fun i => f i x) k = 0) ∧
    (∀ (u : Fin 3 → (Fin 3 → ℝ) → ℝ → ℝ) (σ : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ → ℝ)
      (ρ₀ : (Fin 3 → ℝ) → ℝ),
      (∀ i j t, ContDiff ℝ 1 (fun y => σ i j y t)) →
      (∀ k t, ContDiff ℝ 2 (fun y => u k y t)) →
      (∀ i, ∀ x ∈ V, ∀ t, ρ₀ x * deriv (deriv (fun t' => u i x t')) t =
        ∑ j, pd (fun y => σ i j y t) j x) →
      let Γ := fun (i j : Fin 3) (x : Fin 3 → ℝ) (t : ℝ) =>
        (∑ k, ∑ l, c i j k l x * pd (fun y => u k y t) l x) - σ i j x t
      ∀ i, ∀ x ∈ V, ∀ t, ρ₀ x * deriv (deriv (fun t' => u i x t')) t -
        ∑ j, pd (fun y => ∑ k, ∑ l, c i j k l y * pd (fun z => u k z t) l y) j x =
          -∑ j, pd (fun y => Γ i j y t) j x) ∧
    (∀ (Γ : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ) (w : Fin 3 → (Fin 3 → ℝ) → ℝ)
      (ξ₀ : Fin 3 → ℝ) (ℓ : ℝ),
      (∀ p q, Γ p q = Γ q p) → (∀ p q, ContDiff ℝ 1 (Γ p q)) → 0 < ℓ →
      {ξ | eucNorm (ξ - ξ₀) ≤ ℓ} ⊆ V →
      (∀ p q ξ, ℓ < eucNorm (ξ - ξ₀) → Γ p q ξ = 0) →
      (∀ i, C2Near (w i) (closure V)) → SatisfiesBC bc V c n w →
      (∀ i, ∀ x ∈ V, elasticOp ρ c s w i x = -∑ j, pd (Γ i j) j x) →
      ∀ x ∈ V, ℓ < eucNorm (x - ξ₀) → ∀ m : Fin 3,
        w m x = (∫ ξ, ∑ p, ∑ q, Γ p q ξ * pd (fun ζ => K m p x ζ) q ξ) ∧
        ∀ H : ℝ, (∀ ξ, eucNorm (ξ - ξ₀) ≤ ℓ → ∀ p q,
            Real.sqrt (∑ r, pd (pd (fun ζ => K m p x ζ) q) r ξ ^ 2) ≤ H) →
          |w m x - ∑ p, ∑ q, (∫ ξ, Γ p q ξ) * pd (fun ζ => K m p x ζ) q ξ₀| ≤
            ℓ * H * ∫ ξ, ∑ p, ∑ q, |Γ p q ξ|) ∧
    (∀ (μ : ℝ) (sv ν e₁ e₂ ξ₀ : Fin 3 → ℝ) (P : Set (Fin 2 → ℝ)) (D : (Fin 2 → ℝ) → ℝ),
      0 < μ → eucNorm sv = 1 → eucNorm ν = 1 → ∑ i, sv i * ν i = 0 →
      MeasurableSet P → 0 < volume P → volume P < ⊤ → (∀ a ∈ P, 0 ≤ D a) →
      IntegrableOn D P →
      let A := (volume P).toReal
      let M₀ := μ * ∫ a in P, D a
      let M : Fin 3 → Fin 3 → ℝ := fun p q => M₀ * (sv p * ν q + sv q * ν p)
      (∀ (lam D₀ : ℝ) (p q : Fin 3),
        ∑ i, ∑ j, D₀ * sv i * ν j * isotropicTensor lam μ i j p q =
          μ * D₀ * (sv p * ν q + sv q * ν p)) ∧
      (∀ p q, μ * (∫ a in P, D a * (sv p * ν q + sv q * ν p)) = M p q) ∧
      M₀ = μ * ((∫ a in P, D a) / A) * A ∧
      (∑ p, M p p = 0) ∧
      (∀ p, ∑ q, M p q * (sv q + ν q) / Real.sqrt 2 = M₀ * ((sv p + ν p) / Real.sqrt 2)) ∧
      (∀ p, ∑ q, M p q * cross sv ν q = 0) ∧
      (∀ p, ∑ q, M p q * (ν q - sv q) / Real.sqrt 2 =
        -M₀ * ((ν p - sv p) / Real.sqrt 2)) ∧
      (∀ p q, M₀ * (ν p * sv q + ν q * sv p) = M p q))

/-! ## Knott–Zoeppritz -/

-- Welded bimaterial. Two welded isotropic half-spaces with P speeds
-- $\alpha_j$, S speeds $\beta_j < \alpha_j$ and densities $\rho_j > 0$.
private structure Bimaterial where
  α₁ : ℝ
  β₁ : ℝ
  ρ₁ : ℝ
  α₂ : ℝ
  β₂ : ℝ
  ρ₂ : ℝ
  pos : 0 < β₁ ∧ β₁ < α₁ ∧ 0 < ρ₁ ∧ 0 < β₂ ∧ β₂ < α₂ ∧ 0 < ρ₂

-- Vertical slowness. The slowness $\sqrt{v^{-2} - p^2}$, taken with
-- nonnegative imaginary part when the radicand is negative.
private def vslow (v p : ℝ) : ℂ :=
  if p ^ 2 ≤ 1 / v ^ 2 then (Real.sqrt (1 / v ^ 2 - p ^ 2) : ℂ)
  else Complex.I * (Real.sqrt (p ^ 2 - 1 / v ^ 2) : ℂ)

-- Plane-wave phase factor. $\exp(i \omega (p x + q z - t))$.
private def phase (ω p : ℝ) (q : ℂ) (x z t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ω * ((p * x : ℝ) + q * z - t))

-- Upper half-space displacement. The displacement $(u_x, u_z)$ in $z < 0$:
-- incident P wave $\alpha_1 (p, \xi_1)$, reflected P wave $\alpha_1 (p, -\xi_1) R_{PP}$
-- and reflected SV wave $\beta_1 (-\eta_1, -p) R_{PS}$, with coefficient vector
-- $r = (R_{PP}, R_{PS}, T_{PP}, T_{PS})$.
private def upperField (M : Bimaterial) (ω p : ℝ) (r : Fin 4 → ℂ) (x z t : ℝ) : Fin 2 → ℂ :=
  let ξ := vslow M.α₁ p
  let η := vslow M.β₁ p
  ![M.α₁ * p * phase ω p ξ x z t + M.α₁ * p * r 0 * phase ω p (-ξ) x z t +
      M.β₁ * (-η) * r 1 * phase ω p (-η) x z t,
    M.α₁ * ξ * phase ω p ξ x z t + M.α₁ * (-ξ) * r 0 * phase ω p (-ξ) x z t +
      M.β₁ * (-p) * r 1 * phase ω p (-η) x z t]

-- Lower half-space displacement. The displacement $(u_x, u_z)$ in $z > 0$:
-- transmitted P wave $\alpha_2 (p, \xi_2) T_{PP}$ and transmitted SV wave
-- $\beta_2 (\eta_2, -p) T_{PS}$.
private def lowerField (M : Bimaterial) (ω p : ℝ) (r : Fin 4 → ℂ) (x z t : ℝ) : Fin 2 → ℂ :=
  let ξ := vslow M.α₂ p
  let η := vslow M.β₂ p
  ![M.α₂ * p * r 2 * phase ω p ξ x z t + M.β₂ * η * r 3 * phase ω p η x z t,
    M.α₂ * ξ * r 2 * phase ω p ξ x z t + M.β₂ * (-p) * r 3 * phase ω p η x z t]

-- Interface traction. The tractions $(\sigma_{xz}, \sigma_{zz})$ on $z = 0$ of
-- a field $u$ in a medium with $\mu = \rho \beta^2$ and $\lambda = \rho(\alpha^2 - 2\beta^2)$:
-- $\sigma_{xz} = \mu (\partial_z u_x + \partial_x u_z)$ and
-- $\sigma_{zz} = \lambda (\partial_x u_x + \partial_z u_z) + 2\mu \partial_z u_z$.
private def interfaceTraction (α β ρ : ℝ) (u : ℝ → ℝ → ℝ → Fin 2 → ℂ) (x t : ℝ) : Fin 2 → ℂ :=
  let dx := fun i => deriv (fun x' => u x' 0 t i) x
  let dz := fun i => deriv (fun z => u x z t i) 0
  ![(ρ * β ^ 2 : ℝ) * (dz 0 + dx 1),
    (ρ * (α ^ 2 - 2 * β ^ 2) : ℝ) * (dx 0 + dz 1) + (2 * ρ * β ^ 2 : ℝ) * dz 1]

-- Welded contact. Continuity of $u_x$, $u_z$, $\sigma_{xz}$ and $\sigma_{zz}$
-- at $z = 0$ for all $x$ and $t$.
private def WeldedContact (M : Bimaterial) (ω p : ℝ) (r : Fin 4 → ℂ) : Prop :=
  ∀ x t : ℝ, upperField M ω p r x 0 t = lowerField M ω p r x 0 t ∧
    interfaceTraction M.α₁ M.β₁ M.ρ₁ (upperField M ω p r) x t =
      interfaceTraction M.α₂ M.β₂ M.ρ₂ (lowerField M ω p r) x t

-- Propagation indicator. Equal to $1$ if the vertical slowness
-- $\sqrt{v^{-2} - p^2}$ is real and positive, and $0$ otherwise.
private def propagates (v p : ℝ) : ℝ := if p < 1 / v then 1 else 0

/-- **Knott–Zoeppritz reflection, transmission and energy-flux partition.**
A welded bimaterial consists of two isotropic half-spaces, medium 1 in $z < 0$ and medium 2 in $z >
0$, with P speeds $\alpha_j$, S speeds $\beta_j$ and densities $\rho_j$, where $0 < \beta_j <
\alpha_j$ and $\rho_j > 0$; in medium $j$, $\mu = \rho_j \beta_j^2$ and $\lambda =
\rho_j(\alpha_j^2 - 2\beta_j^2)$. For a horizontal slowness $p$ and a speed $v$, the vertical
slowness is $\sqrt{v^{-2} - p^2}$ when $p^2 \le v^{-2}$ and $i\sqrt{p^2 - v^{-2}}$ otherwise; write
$\xi_j$ and $\eta_j$ for it with $v = \alpha_j$ and $v = \beta_j$. For a frequency $\omega$ and a
coefficient vector $r = (R_{PP}, R_{PS}, T_{PP}, T_{PS}) \in \mathbb{C}^4$, with $E(q) =
\exp(i\omega(px + qz - t))$, the displacement $(u_x, u_z)$ is $\alpha_1 (p, \xi_1) E(\xi_1) +
\alpha_1 (p, -\xi_1) R_{PP} E(-\xi_1) + \beta_1 (-\eta_1, -p) R_{PS} E(-\eta_1)$ in medium 1
(incident P, reflected P and reflected SV waves) and $\alpha_2 (p, \xi_2) T_{PP} E(\xi_2) + \beta_2
(\eta_2, -p) T_{PS} E(\eta_2)$ in medium 2 (transmitted P and SV waves). Welded contact holds for
$(\omega, p, r)$ when $u_x$, $u_z$ and the tractions $\sigma_{xz} = \mu(\partial_z u_x + \partial_x
u_z)$ and $\sigma_{zz} = \lambda(\partial_x u_x + \partial_z u_z) + 2\mu \partial_z u_z$ of the two
media agree at $z = 0$ for all $x$ and $t$. The propagation indicator $\chi_v(p)$ is $1$ if $p <
1/v$ and $0$ otherwise.
1. Plane waves $A_k e^{i(k_k x - \omega_k t)}$ with distinct real pairs $(k_k, \omega_k)$ and
   complex $A_k$, finitely many, summing to zero for all $x, t$ all vanish (so interface
   conditions force one horizontal slowness and frequency: generalized Snell's law);
2. there are a $4 \times 4$ complex matrix $Z(p)$ and a vector $b(p)$ such that for
   $0 \le p < 1/\alpha_1$ and every $\omega > 0$, welded contact is the linear system
   $Z(p) r = b(p)$, independent of $\omega$, and it has exactly one solution $r$ when
   $\det Z(p) \ne 0$;
3. for $\omega > 0$, $0 \le p < 1/\alpha_1$ and welded $r$, with the real numbers
   $\xi_j = \sqrt{\alpha_j^{-2} - p^2}$ and $\eta_j = \sqrt{\beta_j^{-2} - p^2}$ (used only when the
   indicator is $1$) and $E_1 = \rho_1 \alpha_1^2 \xi_1$, the weighted squared coefficients of the
   propagating waves sum to $1$:
   $|R_{PP}|^2 + \frac{\rho_1 \beta_1^2 \eta_1}{E_1} |R_{PS}|^2 \chi_{\beta_1}(p) +
   \frac{\rho_2 \alpha_2^2 \xi_2}{E_1} |T_{PP}|^2 \chi_{\alpha_2}(p) +
   \frac{\rho_2 \beta_2^2 \eta_2}{E_1} |T_{PS}|^2 \chi_{\beta_2}(p) = 1$;
4. at $p = 0$, for $\omega > 0$ and welded $r$, with impedances $Z_j = \rho_j \alpha_j$:
   $R_{PS} = T_{PS} = 0$, $R_{PP} = (Z_2 - Z_1)/(Z_2 + Z_1)$, $T_{PP} = 2Z_1/(Z_1 + Z_2)$ and
   $R_{PP}^2 + (Z_2/Z_1) T_{PP}^2 = 1$.

Sources:
- C. G. Knott, Reflexion and refraction of elastic waves, with seismological applications,
  *Philosophical Magazine* (5) 48 (1899), pp. 64–97,
  [DOI:10.1080/14786449908621305](https://doi.org/10.1080/14786449908621305), credited for items 1
  to 3, as presented in K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University
  Science Books (2002), §5.2.1, p. 128, §5.2.4, pp. 139–145, and §5.2.5, pp. 145–147
  (not read; unverified).
- K. Zoeppritz, Erdbebenwellen VII. VIIb. Über Reflexion und Durchgang seismischer Wellen durch
  Unstetigkeitsflächen, *Nachrichten von der Königlichen Gesellschaft der Wissenschaften zu
  Göttingen, Mathematisch-Physikalische Klasse* (1919), pp. 66–84, credited for items 1 and 2, as
  presented in K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science
  Books (2002), §5.2.1, p. 128, and §5.2.4, pp. 139–145 (not read; unverified).
- K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002),
  §5.2.1, p. 128, and §5.2.4, pp. 139–145, for items 1, 2 and 4, and §5.2.5, pp. 145–147, for
  item 3 (not read; unverified). -/
public theorem_wanted knott_zoeppritz_reflection_transmission (M : Bimaterial) :
    (∀ (N : ℕ) (A : Fin N → ℂ) (kω : Fin N → ℝ × ℝ), Function.Injective kω →
      (∀ x t : ℝ, ∑ j, A j * Complex.exp (Complex.I * ((kω j).1 * x - (kω j).2 * t)) = 0) →
      ∀ j, A j = 0) ∧
    (∃ (Z : ℝ → Matrix (Fin 4) (Fin 4) ℂ) (b : ℝ → Fin 4 → ℂ),
      ∀ p : ℝ, 0 ≤ p → p < 1 / M.α₁ →
        (∀ ω : ℝ, 0 < ω → ∀ r, WeldedContact M ω p r ↔ Matrix.mulVec (Z p) r = b p) ∧
        ((Z p).det ≠ 0 → ∀ ω : ℝ, 0 < ω → ∃! r, WeldedContact M ω p r)) ∧
    (∀ (ω p : ℝ) (r : Fin 4 → ℂ), 0 < ω → 0 ≤ p → p < 1 / M.α₁ → WeldedContact M ω p r →
      let ξ₁ := Real.sqrt (1 / M.α₁ ^ 2 - p ^ 2)
      let η₁ := Real.sqrt (1 / M.β₁ ^ 2 - p ^ 2)
      let ξ₂ := Real.sqrt (1 / M.α₂ ^ 2 - p ^ 2)
      let η₂ := Real.sqrt (1 / M.β₂ ^ 2 - p ^ 2)
      let E := M.ρ₁ * M.α₁ ^ 2 * ξ₁
      ‖r 0‖ ^ 2 + M.ρ₁ * M.β₁ ^ 2 * η₁ / E * ‖r 1‖ ^ 2 * propagates M.β₁ p +
        M.ρ₂ * M.α₂ ^ 2 * ξ₂ / E * ‖r 2‖ ^ 2 * propagates M.α₂ p +
        M.ρ₂ * M.β₂ ^ 2 * η₂ / E * ‖r 3‖ ^ 2 * propagates M.β₂ p = 1) ∧
    (∀ (ω : ℝ) (r : Fin 4 → ℂ), 0 < ω → WeldedContact M ω 0 r →
      let Z₁ := M.ρ₁ * M.α₁
      let Z₂ := M.ρ₂ * M.α₂
      r 1 = 0 ∧ r 3 = 0 ∧ r 0 = ((Z₂ - Z₁) / (Z₂ + Z₁) : ℝ) ∧ r 2 = (2 * Z₁ / (Z₁ + Z₂) : ℝ) ∧
      ((Z₂ - Z₁) / (Z₂ + Z₁)) ^ 2 + Z₂ / Z₁ * (2 * Z₁ / (Z₁ + Z₂)) ^ 2 = 1)

/-! ## Lamb's problem -/

-- Vertical radical. $\gamma_v(p) = (v^{-2} - p^2)^{1/2}$ on the principal
-- branch: cut on the real rays $|p| \ge 1/v$, with positive real part on the
-- imaginary axis.
private def gammaV (v : ℝ) (p : ℂ) : ℂ := ((1 / v ^ 2 : ℝ) - p ^ 2) ^ (1 / 2 : ℂ)

-- Cut plane. $\mathbb{C} \setminus \{p \in \mathbb{R} : |p| \ge 1/v\}$.
private def cutPlane (v : ℝ) : Set ℂ := {p | ¬ (p.im = 0 ∧ 1 / v ≤ |p.re|)}

-- Cagniard path. $p(t) = (x t + i z \sqrt{t^2 - r^2/v^2})/r^2$ with
-- $r^2 = x^2 + z^2$.
private def cagniardPath (v x z t : ℝ) : ℂ :=
  ((x * t / (x ^ 2 + z ^ 2) : ℝ) : ℂ) +
    Complex.I * (z * Real.sqrt (t ^ 2 - (x ^ 2 + z ^ 2) / v ^ 2) / (x ^ 2 + z ^ 2) : ℝ)

-- Rayleigh function.
-- $R(p) = (\beta^{-2} - 2p^2)^2 + 4p^2 \gamma_\alpha(p) \gamma_\beta(p)$.
private def rayleighFn (α β : ℝ) (p : ℂ) : ℂ :=
  ((1 / β ^ 2 : ℝ) - 2 * p ^ 2) ^ 2 + 4 * p ^ 2 * gammaV α p * gammaV β p

-- Rayleigh function on the real axis. For real $p$ beyond $1/\beta$:
-- $(\beta^{-2} - 2p^2)^2 - 4p^2 \sqrt{p^2 - \alpha^{-2}} \sqrt{p^2 - \beta^{-2}}$.
private def rayleighReal (α β p : ℝ) : ℝ :=
  (1 / β ^ 2 - 2 * p ^ 2) ^ 2 -
    4 * p ^ 2 * Real.sqrt (p ^ 2 - 1 / α ^ 2) * Real.sqrt (p ^ 2 - 1 / β ^ 2)

/-- **Lamb's problem and the Cagniard–de Hoop method.**
Let $0 < \beta < \alpha$ be the S and P speeds. For a speed $v > 0$, let
$\gamma_v(p) = (v^{-2} - p^2)^{1/2}$ with the principal branch of the square root, cut on the real
rays $|p| \ge 1/v$ and with positive real part on the imaginary axis, and let the cut plane be
$\mathbb{C} \setminus \{p \in \mathbb{R} : |p| \ge 1/v\}$. For $x \ge 0$, $z > 0$ and
$r = \sqrt{x^2 + z^2}$, the Cagniard path is
$p(t) = (x t + i z \sqrt{t^2 - r^2/v^2})/r^2$ for $t \ge r/v$. The Rayleigh function is
$R(p) = (\beta^{-2} - 2p^2)^2 + 4p^2 \gamma_\alpha(p) \gamma_\beta(p)$, and on the real axis beyond
$1/\beta$ it is $R(q) = (\beta^{-2} - 2q^2)^2 - 4q^2 \sqrt{q^2 - \alpha^{-2}} \sqrt{q^2 -
\beta^{-2}}$.
1. For $v \in \{\alpha, \beta\}$, $F$ holomorphic on the cut plane for $v$ with $F(\bar p) =
   \overline{F(p)}$ and polynomial growth ($|F(p)| \le C|p|^N$ for $|p| \ge R_0$), $x \ge 0$ and
   $z > 0$: for $t \ge r/v$ the Cagniard path lies in the closed first quadrant and solves $p x +
   \gamma_v(p) z = t$; and for every $s > 0$ the Laplace transform of $U(t) = \frac{1}{\pi} H(t -
   r/v) \operatorname{Im}[F(p(t)) p'(t)]$ at $s$ equals $\operatorname{Re} \frac{1}{2\pi}
   \int_{-\infty}^{\infty} F(iy) e^{-s(iyx + \gamma_v(iy) z)} \, dy$, the real part of
   $\frac{1}{2\pi i} \int_{-i\infty}^{i\infty} F(p) e^{-s(px + \gamma_v z)} \, dp$;
2. for $p$ in the cut plane for $\alpha$ and $s > 0$, a free-surface P–SV evanescent wave
   $u = (u_x, u_z) = A (p, \gamma_\alpha) e^{-s(px + \gamma_\alpha z)} +
   B (\gamma_\beta, -p) e^{-s(px + \gamma_\beta z)}$ with $(A, B) \ne (0, 0)$ has zero normal and
   shear traction at the surface point $x = z = 0$, that is,
   $(\alpha^2 - 2\beta^2)\partial_x u_x + \alpha^2 \partial_z u_z = 0$ and
   $\partial_z u_x + \partial_x u_z = 0$ there, iff $R(p) = 0$ (the full line-load sum and surface
   pulse asymptotics are not formalized here);
3. $R$ has no zeros in the cut plane for $\alpha$ off the real axis, and there is a unique
   $c_R \in (0, \beta)$ such that the real zeros $q$ of $R$ with $|q| > 1/\beta$ are exactly
   $q = \pm 1/c_R$.

Sources:
- H. Lamb, On the propagation of tremors over the surface of an elastic solid, *Philosophical
  Transactions of the Royal Society of London A* 203 (1904), pp. 1–42,
  [DOI:10.1098/rsta.1904.0013](https://doi.org/10.1098/rsta.1904.0013), credited for items 2 and 3,
  as presented in K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science
  Books (2002), §6.3, pp. 209–218, and §6.4, pp. 218–235 (not read; unverified).
- A. T. de Hoop, A modification of Cagniard's method for solving seismic pulse problems, *Applied
  Scientific Research B* 8 (1960), pp. 349–356,
  [DOI:10.1007/bf02920068](https://doi.org/10.1007/bf02920068), credited for the contour
  modification in item 1, as presented in K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd
  ed., University Science Books (2002), §6.4, pp. 218–235 (not read; unverified).
- K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002),
  §6.4, pp. 218–235, for items 1 to 3, and §6.3, pp. 209–218, for the Rayleigh pole in item 3
  (not read; unverified). -/
public theorem_wanted lamb_problem_cagniard_de_hoop_greens_function
    (α β : ℝ) (hβ : 0 < β) (hαβ : β < α) :
    (∀ (v : ℝ) (F : ℂ → ℂ) (x z : ℝ), (v = α ∨ v = β) →
      DifferentiableOn ℂ F (cutPlane v) →
      (∀ p, F (starRingEnd ℂ p) = starRingEnd ℂ (F p)) →
      (∃ (N : ℕ) (C R₀ : ℝ), ∀ p : ℂ, R₀ ≤ ‖p‖ → ‖F p‖ ≤ C * ‖p‖ ^ N) →
      0 ≤ x → 0 < z →
      let r := Real.sqrt (x ^ 2 + z ^ 2)
      (∀ t : ℝ, r / v ≤ t →
        0 ≤ (cagniardPath v x z t).re ∧ 0 ≤ (cagniardPath v x z t).im ∧
        cagniardPath v x z t * x + gammaV v (cagniardPath v x z t) * z = t) ∧
      ∀ s : ℝ, 0 < s →
        (∫ t in Ioi (r / v), Real.exp (-s * t) * ((1 / Real.pi) *
          (F (cagniardPath v x z t) * deriv (cagniardPath v x z) t).im)) =
          ((1 / (2 * Real.pi)) * ∫ y : ℝ, F (Complex.I * y) *
            Complex.exp (-(s : ℂ) * (Complex.I * y * x + gammaV v (Complex.I * y) * z))).re) ∧
    (∀ p ∈ cutPlane α, ∀ s : ℝ, 0 < s →
      (∃ A B : ℂ, (A ≠ 0 ∨ B ≠ 0) ∧
        let ux : ℝ → ℝ → ℂ := fun x z =>
          A * p * Complex.exp (-(s : ℂ) * (p * x + gammaV α p * z)) +
          B * gammaV β p * Complex.exp (-(s : ℂ) * (p * x + gammaV β p * z))
        let uz : ℝ → ℝ → ℂ := fun x z =>
          A * gammaV α p * Complex.exp (-(s : ℂ) * (p * x + gammaV α p * z)) -
          B * p * Complex.exp (-(s : ℂ) * (p * x + gammaV β p * z))
        (((α ^ 2 - 2 * β ^ 2 : ℝ) : ℂ) * deriv (fun x => ux x 0) 0 +
          ((α ^ 2 : ℝ) : ℂ) * deriv (fun z => uz 0 z) 0 = 0) ∧
        deriv (fun z => ux 0 z) 0 + deriv (fun x => uz x 0) 0 = 0) ↔
      rayleighFn α β p = 0) ∧
    (∀ p ∈ cutPlane α, p.im ≠ 0 → rayleighFn α β p ≠ 0) ∧
    (∃! cR : ℝ, cR ∈ Ioo 0 β ∧ rayleighReal α β (1 / cR) = 0 ∧
      ∀ q : ℝ, 1 / β < |q| → (rayleighReal α β |q| = 0 ↔ |q| = 1 / cR))

/-! ## Normal-mode splitting -/

-- Rotation about the polar axis. Rotation by angle $\phi$ about the $x_3$
-- axis.
private def rotZ (φ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.cos φ * x 0 - Real.sin φ * x 1, Real.sin φ * x 0 + Real.cos φ * x 1, x 2]

-- Solid spherical harmonic. The function $Y$ is a solid spherical harmonic
-- of degree $l$ and order $m$: a nonzero harmonic $C^2$ function, homogeneous of
-- degree $l$, with $Y(R_\phi x) = e^{i m \phi} Y(x)$ for the rotations $R_\phi$ about
-- the polar axis.
private def IsSolidHarmonic (l : ℕ) (m : ℤ) (Y : (Fin 3 → ℝ) → ℂ) : Prop :=
  ContDiff ℝ 2 Y ∧ (∀ x (r : ℝ), 0 < r → Y (r • x) = ((r ^ l : ℝ) : ℂ) * Y x) ∧
  (∀ x, ∑ i, pd (pd Y i) i x = 0) ∧
  (∀ φ x, Y (rotZ φ x) = Complex.exp (Complex.I * m * φ) * Y x) ∧ Y ≠ 0

-- Surface harmonic. $\hat Y(x) = Y(x)/|x|^l$, the degree-zero extension.
private def surfHarm (l : ℕ) (Y : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  Y x / ((eucNorm x ^ l : ℝ) : ℂ)

-- Spheroidal field. $U(r) \hat Y \hat r + V(r) \nabla_1 \hat Y$, with
-- $\nabla_1 \hat Y = r \nabla \hat Y$.
private def spheroidal (l : ℕ) (U V : ℝ → ℝ) (Y : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : Fin 3 → ℂ :=
  fun i => (U (eucNorm x) : ℂ) * surfHarm l Y x * ((x i / eucNorm x : ℝ) : ℂ) +
    (V (eucNorm x) * eucNorm x : ℝ) * pd (surfHarm l Y) i x

-- Toroidal field. $W(r) (-\hat r \times \nabla_1 \hat Y)$.
private def toroidal (l : ℕ) (W : ℝ → ℝ) (Y : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : Fin 3 → ℂ :=
  let g : Fin 3 → ℂ := fun i => (eucNorm x : ℂ) * pd (surfHarm l Y) i x
  let e : Fin 3 → ℂ := fun i => ((x i / eucNorm x : ℝ) : ℂ)
  fun i => -(W (eucNorm x) : ℂ) *
    ![e 1 * g 2 - e 2 * g 1, e 2 * g 0 - e 0 * g 2, e 0 * g 1 - e 1 * g 0] i

-- Coriolis matrix element.
-- $\int_{|x| < a} \rho \, \bar s \cdot (i \hat z \times s') \, dV$.
private def coriolisElem (a : ℝ) (ρ : ℝ → ℝ) (u v : (Fin 3 → ℝ) → Fin 3 → ℂ) : ℂ :=
  ∫ x in {x : Fin 3 → ℝ | eucNorm x < a}, (ρ (eucNorm x) : ℂ) *
    (starRingEnd ℂ (u x 0) * (Complex.I * -v x 1) +
      starRingEnd ℂ (u x 1) * (Complex.I * v x 0))

-- Weighted overlap. $\int_{|x| < a} w(|x|) P(x) \, \bar s \cdot s' \, dV$.
private def overlap (a : ℝ) (w : ℝ → ℝ) (P : (Fin 3 → ℝ) → ℝ) (u v : (Fin 3 → ℝ) → Fin 3 → ℂ) : ℂ :=
  ∫ x in {x : Fin 3 → ℝ | eucNorm x < a},
    (w (eucNorm x) * P x : ℝ) * ∑ i, starRingEnd ℂ (u x i) * v x i

/-- **Rotational and elliptical splitting of normal modes.**
Let $a > 0$, let $\rho$ be continuous and positive on $[0, a]$, and let $l \ge 1$. A solid spherical
harmonic of degree $l$ and order $m$ is a nonzero harmonic $C^2$ function $Y : \mathbb{R}^3 \to
\mathbb{C}$, homogeneous of degree $l$ ($Y(tx) = t^l Y(x)$ for $t > 0$), with $Y(R_\phi x) = e^{i m
\phi} Y(x)$ for every rotation $R_\phi$ by angle $\phi$ about the polar axis $x_3$. Let $Y_m$, $m
= -l, \dots, l$, be such harmonics of degree $l$ and order $m$. With $r = |x|$, $\hat r = x/r$, the
surface harmonic $\hat Y(x) = Y(x)/|x|^l$ and $\nabla_1 \hat Y = r \nabla \hat Y$, the spheroidal
field of $Y$ with radial functions $U, V$ is $U(r) \hat Y \hat r + V(r) \nabla_1 \hat Y$, and the
toroidal field with radial function $W$ is $-W(r) \, \hat r \times \nabla_1 \hat Y$. For fields $u,
u'$ on the ball $|x| < a$, the Coriolis element is $\int_{|x| < a} \rho(|x|) \, \bar u \cdot (i \hat
z \times u') \, dV$ and the overlap with weight $w(r) P(x)$ is $\int_{|x| < a} w(|x|) P(x) \, \bar u
\cdot u' \, dV$. Then:
1. for $U, V$ of class $C^1$ on $[0, a]$, not both the zero function, with
   $\beta = \int_0^a \rho (2UV + V^2) r^2 \, dr / \int_0^a \rho (U^2 + l(l+1) V^2) r^2 \, dr$, the
   Coriolis elements of the spheroidal fields of $Y_m$ and $Y_{m'}$ ($|m|, |m'| \le l$) vanish for
   $m \ne m'$ and equal $m \beta$ times the kinetic norm (the overlap with weight $\rho$) for
   $m = m'$; the same holds for the toroidal fields of a nonzero $W$ of class $C^1$ on $[0, a]$
   with $\beta = 1/(l(l+1))$; to first order in the rotation rate $\Omega$ this gives
   $\omega_m = \omega_0 + m \beta \Omega$ (equally spaced);
2. for an axisymmetric degree-2 (ellipticity) perturbation $q(r) P_2(\cos\theta)$, with $q$
   continuous on $[0, a]$ and $P_2(\cos\theta) = (3x_3^2/|x|^2 - 1)/2$, and any $U, V$ of class
   $C^1$ on $[0, a]$, there are $A, C \in \mathbb{C}$ such that the overlaps with weight
   $q(r) P_2(\cos\theta)$ of the spheroidal fields of $Y_m$ and $Y_{m'}$ vanish for $m \ne m'$ and
   equal $(A + C m^2)$ times the unweighted norm $\int_{|x| < a} |u|^2 \, dV$ for $m = m'$, even in
   $m$, so without rotation $\pm m$ stay degenerate.

Sources:
- G. Backus and F. Gilbert, The rotational splitting of the free oscillations of the Earth,
  *Proceedings of the National Academy of Sciences of the USA* 47 (1961), pp. 362–371,
  [DOI:10.1073/pnas.47.3.362](https://doi.org/10.1073/pnas.47.3.362), credited for item 1, as
  presented in F. A. Dahlen and J. Tromp, *Theoretical Global Seismology*, Princeton University
  Press (1998), [DOI:10.1515/9780691216157](https://doi.org/10.1515/9780691216157),
  §14.1, pp. 597–603 (not read; unverified).
- F. A. Dahlen, The normal modes of a rotating, elliptical Earth, *Geophysical Journal of the Royal
  Astronomical Society* 16 (1968), pp. 329–367,
  [DOI:10.1111/j.1365-246x.1968.tb00229.x](https://doi.org/10.1111/j.1365-246x.1968.tb00229.x),
  credited for item 2, as presented in F. A. Dahlen and J. Tromp, *Theoretical Global Seismology*,
  Princeton University Press (1998),
  [DOI:10.1515/9780691216157](https://doi.org/10.1515/9780691216157), §14.2, pp. 604–642
  (not read; unverified).
- F. A. Dahlen and J. Tromp, *Theoretical Global Seismology*, Princeton University Press (1998),
  [DOI:10.1515/9780691216157](https://doi.org/10.1515/9780691216157), §14.1, pp. 597–603, and
  §14.2, pp. 604–642, for items 1 and 2 (not read; unverified). -/
public theorem_wanted dahlen_normal_mode_rotational_splitting
    (a : ℝ) (ha : 0 < a) (ρ : ℝ → ℝ) (hρ : ContinuousOn ρ (Icc 0 a) ∧ ∀ r ∈ Icc 0 a, 0 < ρ r)
    (l : ℕ) (hl : 1 ≤ l) (Y : ℤ → (Fin 3 → ℝ) → ℂ)
    (hY : ∀ m : ℤ, |m| ≤ l → IsSolidHarmonic l m (Y m)) :
    (∀ U V : ℝ → ℝ, ContDiffOn ℝ 1 U (Icc 0 a) → ContDiffOn ℝ 1 V (Icc 0 a) →
      (U ≠ 0 ∨ V ≠ 0) →
      let β := (∫ r in (0 : ℝ)..a, ρ r * (2 * U r * V r + V r ^ 2) * r ^ 2) /
        ∫ r in (0 : ℝ)..a, ρ r * (U r ^ 2 + l * (l + 1) * V r ^ 2) * r ^ 2
      ∀ m m' : ℤ, |m| ≤ l → |m'| ≤ l →
        coriolisElem a ρ (spheroidal l U V (Y m)) (spheroidal l U V (Y m')) =
          if m = m' then ((m * β : ℝ) : ℂ) *
            overlap a ρ (fun _ => 1) (spheroidal l U V (Y m)) (spheroidal l U V (Y m))
          else 0) ∧
    (∀ W : ℝ → ℝ, ContDiffOn ℝ 1 W (Icc 0 a) → W ≠ 0 →
      ∀ m m' : ℤ, |m| ≤ l → |m'| ≤ l →
        coriolisElem a ρ (toroidal l W (Y m)) (toroidal l W (Y m')) =
          if m = m' then ((m / (l * (l + 1)) : ℝ) : ℂ) *
            overlap a ρ (fun _ => 1) (toroidal l W (Y m)) (toroidal l W (Y m))
          else 0) ∧
    (∀ q : ℝ → ℝ, ContinuousOn q (Icc 0 a) →
      let P₂ : (Fin 3 → ℝ) → ℝ := fun x => (3 * x 2 ^ 2 / eucNorm x ^ 2 - 1) / 2
      ∀ U V : ℝ → ℝ, ContDiffOn ℝ 1 U (Icc 0 a) → ContDiffOn ℝ 1 V (Icc 0 a) →
        ∃ A C : ℂ, ∀ m m' : ℤ, |m| ≤ l → |m'| ≤ l →
          overlap a q P₂ (spheroidal l U V (Y m)) (spheroidal l U V (Y m')) =
            if m = m' then (A + C * (m : ℂ) ^ 2) *
              overlap a (fun _ => 1) (fun _ => 1) (spheroidal l U V (Y m))
                (spheroidal l U V (Y m))
            else 0)

end

end WantedExt.EarthScience.SeismicWavesSourcesFreeOscillationsWanted
