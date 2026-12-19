/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Nonlinear GFD stability and the primitive equations

Formal target statements for two results on large-scale geophysical flows: Arnol'd's first and
second nonlinear stability theorems for steady two-dimensional Euler and equivalent-barotropic
quasi-geostrophic flows, and the Cao–Titi global well-posedness of the three-dimensional viscous
primitive equations. The plane is modelled as $\mathbb{R} \times \mathbb{R}$ and the layer as
$(\mathbb{R} \times \mathbb{R}) \times \mathbb{R}$ with Lebesgue product measure. Sobolev
regularity is encoded by explicit weak-derivative witnesses, and boundary traces by an averaged
boundary-strip condition.
-/

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology

namespace WantedExt.EarthScience.NonlinearGFDStabilityPrimitiveEqsWanted

noncomputable section

/-! ### Plane calculus and domains -/

-- Partial derivative in the first coordinate.
-- The partial derivative $\partial_x f(x) = Df(x)(1, 0)$ of a scalar field $f$ on the plane
-- $\mathbb{R}^2$.
private def pdx (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ f x (1, 0)

-- Partial derivative in the second coordinate.
-- The partial derivative $\partial_y f(x) = Df(x)(0, 1)$ of a scalar field $f$ on the plane
-- $\mathbb{R}^2$.
private def pdy (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ f x (0, 1)

-- Planar Laplacian.
-- The Laplacian $\Delta f = \partial_x^2 f + \partial_y^2 f$ of a scalar field $f$ on the plane.
private def lap2 (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  pdx (pdx f) x + pdy (pdy f) x

-- Squared planar gradient.
-- The squared Euclidean gradient $|\nabla f|^2 = (\partial_x f)^2 + (\partial_y f)^2$ on the
-- plane.
private def gradSq2 (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  pdx f x ^ 2 + pdy f x ^ 2

-- Smooth defining function.
-- $\varrho$ is a $C^\infty$ defining function of the plane domain $D$: $\varrho \in C^k$ for every
-- $k \in \mathbb{N}$, $D = \{\varrho < 0\}$, and $\nabla \varrho \neq 0$ on $\{\varrho = 0\}$ (so
-- $\partial D = \{\varrho = 0\}$ is a $C^\infty$ curve with outward normal
-- $\nabla \varrho / |\nabla \varrho|$).
private def IsDefiningFunction (D : Set (ℝ × ℝ)) (ϱ : ℝ × ℝ → ℝ) : Prop :=
  (∀ n : ℕ, ContDiff ℝ n ϱ) ∧ D = {x | ϱ x < 0} ∧ ∀ x, ϱ x = 0 → fderiv ℝ ϱ x ≠ 0

-- Smooth bounded plane domain.
-- A bounded plane domain (connected open set) with $C^\infty$ boundary.
private def IsSmoothBoundedPlaneDomain (D : Set (ℝ × ℝ)) : Prop :=
  IsConnected D ∧ Bornology.IsBounded D ∧ ∃ ϱ : ℝ × ℝ → ℝ, IsDefiningFunction D ϱ

-- Dirichlet Rayleigh quotients.
-- The Rayleigh quotients $\int |\nabla \phi|^2 / \int \phi^2$ of nonzero $C^1$ functions $\phi$
-- with compact support in $D$.
private def dirichletRayleighQuotients (D : Set (ℝ × ℝ)) : Set ℝ :=
  {r | ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D ∧ φ ≠ 0 ∧
    r = (∫ x, gradSq2 φ x) / ∫ x, φ x ^ 2}

-- First Dirichlet eigenvalue.
-- The smallest eigenvalue $\lambda_1$ of $-\Delta$ on $D$ with homogeneous Dirichlet boundary
-- condition, by its variational characterization
-- $\lambda_1 = \inf \{\int |\nabla \phi|^2 / \int \phi^2 : \phi \in C^1_c(D), \phi \neq 0\}$.
private def dirichletFirstEigenvalue (D : Set (ℝ × ℝ)) : ℝ :=
  sInf (dirichletRayleighQuotients D)

/-! ### Arnol'd stability -/

-- Classical quasi-geostrophic solution.
-- A classical solution on $[0, T)$ of $\partial_t q + u \cdot \nabla q = 0$,
-- $q = \Delta \psi - \kappa^2 \psi + b$, $u = (-\partial_y \psi, \partial_x \psi)$, in $D$:
-- $\psi$ is jointly $C^1$ on $[0, T) \times \bar D$ and $\psi(\cdot, t) \in C^2(\bar D)$ with
-- $\psi(\cdot, t) = 0$ on $\partial D$; $q \in C^1([0, T) \times \bar D)$; and the relation and
-- evolution equation hold (evolution for $0 < t < T$, one-sided at $t = 0$ by continuity), in $D$
-- and hence on $\bar D$.
private def IsClassicalQGSolution (D : Set (ℝ × ℝ)) (κ : ℝ) (b : ℝ × ℝ → ℝ) (T : ℝ)
    (ψ q : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => ψ z.1 z.2) (Ico 0 T ×ˢ closure D) ∧
  (∀ t ∈ Ico 0 T, ContDiffOn ℝ 2 (ψ t) (closure D)) ∧
  (∀ t ∈ Ico 0 T, ∀ x ∈ frontier D, ψ t x = 0) ∧
  ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => q z.1 z.2) (Ico 0 T ×ˢ closure D) ∧
  (∀ t ∈ Ico 0 T, ∀ x ∈ D, q t x = lap2 (ψ t) x - κ ^ 2 * ψ t x + b x) ∧
  ∀ t ∈ Ioo 0 T, ∀ x ∈ D,
    deriv (fun τ => q τ x) t - pdy (ψ t) x * pdx (q t) x + pdx (ψ t) x * pdy (q t) x = 0

-- Perturbation energy.
-- The perturbation energy $E(t) = \int_D (|\nabla \psi'|^2 + \kappa^2 \psi'^2)$, where
-- $\psi' = \psi(\cdot, t) - \psi_s$.
private def perturbationEnergy (D : Set (ℝ × ℝ)) (κ : ℝ) (ψ : ℝ → ℝ × ℝ → ℝ) (ψs : ℝ × ℝ → ℝ)
    (t : ℝ) : ℝ :=
  ∫ x in D, (gradSq2 (fun y => ψ t y - ψs y) x + κ ^ 2 * (ψ t x - ψs x) ^ 2)

-- Perturbation enstrophy.
-- The perturbation enstrophy $Z(t) = \int_D q'^2$, where $q' = q(\cdot, t) - q_s$.
private def perturbationEnstrophy (D : Set (ℝ × ℝ)) (q : ℝ → ℝ × ℝ → ℝ) (qs : ℝ × ℝ → ℝ) (t : ℝ) :
    ℝ :=
  ∫ x in D, (q t x - qs x) ^ 2

/-- **Arnol'd's first and second nonlinear stability theorems.**
For a function $f$ on $\mathbb{R}^2$ write $\partial_x f = Df\,(1, 0)$, $\partial_y f = Df\,(0,
1)$, $\Delta f = \partial_x^2 f + \partial_y^2 f$ and $|\nabla f|^2 = (\partial_x f)^2 +
(\partial_y f)^2$.
Let $D \subseteq \mathbb{R}^2$ be connected, bounded and simply connected, with a function
$\varrho$ of class $C^n$ for every $n$ such that $D = \{\varrho < 0\}$ and $D\varrho(x) \neq 0$
whenever $\varrho(x) = 0$. Let $\lambda_1$ be the infimum of the quotients $\int |\nabla \phi|^2
/ \int \phi^2$ over nonzero functions $\phi$ of class $C^1$ with compact support contained in
$D$.
Let $\kappa \ge 0$, $b$ of class $C^1$ on $\bar D$, $\psi_s$ of class $C^2$ on $\bar D$ with
$\psi_s = 0$ on $\partial D$, $q_s$ of class $C^1$ on $\bar D$ with $q_s = \Delta \psi_s -
\kappa^2 \psi_s + b$ on $D$, and $\Phi$ of class $C^1$ on $\mathbb{R}$ with $\psi_s = \Phi(q_s)$
on $\bar D$.
For $T > 0$, a classical solution on $[0, T)$ is a pair of functions $\psi(t, x)$, $q(t, x)$,
both jointly of class $C^1$ on $[0, T) \times \bar D$, such that for $t \in [0, T)$, $\psi(t,
\cdot)$ is of class $C^2$ on $\bar D$, vanishes on $\partial D$, and $q(t, \cdot) = \Delta
\psi(t, \cdot) - \kappa^2 \psi(t, \cdot) + b$ on $D$, and for $0 < t < T$, $\partial_t q -
\partial_y \psi\, \partial_x q + \partial_x \psi\, \partial_y q = 0$ on $D$. Put $E(t) = \int_D
(|\nabla(\psi(t, \cdot) - \psi_s)|^2 + \kappa^2 (\psi(t, \cdot) - \psi_s)^2)$ and $Z(t) = \int_D
(q(t, \cdot) - q_s)^2$. Then for every $T > 0$, every classical solution on $[0, T)$ and every
$t \in [0, T)$:
1.  if $0 < c \le C$ and $c \le \Phi' \le C$ on $\mathbb{R}$, then $E(t) + c Z(t) \le E(0) + C
   Z(0)$;
2.  if $(\lambda_1 + \kappa^2)^{-1} < c \le C$ and $c \le -\Phi' \le C$ on $\mathbb{R}$, then
   $(c - (\lambda_1 + \kappa^2)^{-1}) Z(t) \le C Z(0)$.

Sources:
-  V. I. Arnold, Conditions for nonlinear stability of stationary plane curvilinear flows of an
  ideal fluid, *Doklady Akademii Nauk SSSR* 162(5) (1965), pp. 975–978; English translation in
  *Soviet Mathematics Doklady* 6 (1965), pp. 773–777 (not read; unverified).
-  V. I. Arnold, On an a priori estimate in the theory of hydrodynamical stability, *Izvestiya
  Vysshikh Uchebnykh Zavedenii, Matematika* 1966(5) (1966), pp. 3–5; reprinted in *Vladimir I.
  Arnold: Collected Works*, Vol. 2, Springer (2014), pp. 29–31, DOI: 10.1007/978-3-642-31031-7_6
  (not read; unverified).
-  D. D. Holm, J. E. Marsden, T. Ratiu and A. Weinstein, Nonlinear stability of fluid and plasma
  equilibria, *Physics Reports* 123(1–2) (1985), pp. 1–116, DOI: 10.1016/0370-1573(85)90028-6,
  Section 3, pp. 18–26 (not read; unverified).
-  M. E. McIntyre and T. G. Shepherd, An exact local conservation theorem for finite-amplitude
  disturbances to non-parallel shear flows, with remarks on Hamiltonian structure and on
  Arnol'd's stability theorems, *Journal of Fluid Mechanics* 181 (1987), pp. 527–565, DOI:
  10.1017/S0022112087002209, Section 5, pp. 545–552 (not read; unverified).
-  V. I. Arnold and B. A. Khesin, *Topological Methods in Hydrodynamics*, Springer (1998), DOI:
  10.1007/b97593, Chapter II, Section 4, Theorems 4.3–4.6 (not read; unverified). -/
public theorem_wanted arnold_nonlinear_stability_theorems
    (D : Set (ℝ × ℝ)) (hD : IsSmoothBoundedPlaneDomain D) (hDsc : SimplyConnectedSpace D)
    (κ : ℝ) (hκ : 0 ≤ κ) (b : ℝ × ℝ → ℝ) (hb : ContDiffOn ℝ 1 b (closure D))
    (ψs qs : ℝ × ℝ → ℝ) (hψs : ContDiffOn ℝ 2 ψs (closure D))
    (hψs0 : ∀ x ∈ frontier D, ψs x = 0) (hqs : ContDiffOn ℝ 1 qs (closure D))
    (hqs_def : ∀ x ∈ D, qs x = lap2 ψs x - κ ^ 2 * ψs x + b x)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ 1 Φ) (hψsΦ : ∀ x ∈ closure D, ψs x = Φ (qs x)) :
    (∀ c C : ℝ, 0 < c → c ≤ C → (∀ s : ℝ, c ≤ deriv Φ s ∧ deriv Φ s ≤ C) →
      ∀ (T : ℝ) (ψ q : ℝ → ℝ × ℝ → ℝ), 0 < T → IsClassicalQGSolution D κ b T ψ q →
        ∀ t ∈ Ico 0 T,
          perturbationEnergy D κ ψ ψs t + c * perturbationEnstrophy D q qs t ≤
            perturbationEnergy D κ ψ ψs 0 + C * perturbationEnstrophy D q qs 0) ∧
    (∀ c C : ℝ, (dirichletFirstEigenvalue D + κ ^ 2)⁻¹ < c → c ≤ C →
      (∀ s : ℝ, c ≤ -deriv Φ s ∧ -deriv Φ s ≤ C) →
      ∀ (T : ℝ) (ψ q : ℝ → ℝ × ℝ → ℝ), 0 < T → IsClassicalQGSolution D κ b T ψ q →
        ∀ t ∈ Ico 0 T,
          (c - (dirichletFirstEigenvalue D + κ ^ 2)⁻¹) * perturbationEnstrophy D q qs t ≤
            C * perturbationEnstrophy D q qs 0)

/-! ### Sobolev encoding for the primitive equations -/

-- Layer points.
-- Points $X = ((x, y), z)$ of the layer $\mathbb{R}^2 \times \mathbb{R}$.
private abbrev Layer3 : Type := (ℝ × ℝ) × ℝ

-- Layer coordinate directions.
-- The coordinate directions $e_x = ((1, 0), 0)$, $e_y = ((0, 1), 0)$ and $e_z = ((0, 0), 1)$ of
-- the layer, indexed by $0, 1, 2$.
private def layerDir : Fin 3 → Layer3 :=
  ![((1, 0), 0), ((0, 1), 0), ((0, 0), 1)]

-- Ocean layer.
-- The ocean layer $\Omega = M \times (-h, 0)$.
private def layerDomain (M : Set (ℝ × ℝ)) (h : ℝ) : Set Layer3 :=
  M ×ˢ Ioo (-h) 0

-- Square integrability.
-- $f$ is square integrable for $\mu$: it is almost everywhere strongly measurable and
-- $\int f^2 \, d\mu < \infty$.
private def IsSqIntegrable {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) : Prop :=
  AEStronglyMeasurable f μ ∧ Integrable (fun x => f x ^ 2) μ

-- Test function.
-- A test function on an open set $U$: of class $C^k$ for every $k \in \mathbb{N}$ and compactly
-- supported in $U$.
private def IsTestFunction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set E)
    (φ : E → ℝ) : Prop :=
  (∀ n : ℕ, ContDiff ℝ n φ) ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

-- Directional weak derivative.
-- $g$ is the weak derivative of $f$ in direction $e$ on $U$: $f$ and $g$ are integrable on every
-- compact subset of $U$, and $\int_U f \, \partial_e \phi = -\int_U g \, \phi$ for every test
-- function $\phi$ on $U$.
private def IsWeakDirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    (U : Set E) (e : E) (f g : E → ℝ) : Prop :=
  (∀ K ⊆ U, IsCompact K → IntegrableOn f K ∧ IntegrableOn g K) ∧
    ∀ φ : E → ℝ, IsTestFunction U φ →
      ∫ x in U, f x * fderiv ℝ φ x e = -∫ x in U, g x * φ x

-- First-order Sobolev regularity.
-- $g \in H^1(\Omega)$ with weak gradient
-- $(\partial_x g, \partial_y g, \partial_z g) \in L^2(\Omega)^3$, given by the three supplied
-- component functions.
private def IsH1 (Ω : Set Layer3) (g : Layer3 → ℝ) (dg : Fin 3 → Layer3 → ℝ) : Prop :=
  IsSqIntegrable (volume.restrict Ω) g ∧ ∀ i : Fin 3,
    IsSqIntegrable (volume.restrict Ω) (dg i) ∧ IsWeakDirDeriv Ω (layerDir i) g (dg i)

-- Top boundary strip.
-- The strip $\{z > -\varepsilon\}$ near the top boundary $\Gamma_u = M \times \{0\}$.
private def topStrip (ε : ℝ) : Set Layer3 :=
  {X | -ε < X.2}

-- Bottom boundary strip.
-- The strip $\{z < -h + \varepsilon\}$ near the bottom boundary $\Gamma_b = M \times \{-h\}$.
private def bottomStrip (h ε : ℝ) : Set Layer3 :=
  {X | X.2 < -h + ε}

-- Side boundary strip.
-- The strip $\{((x, y), z) : \operatorname{dist}((x, y), \mathbb{R}^2 \setminus M) < \varepsilon\}$
-- near the side boundary $\Gamma_s = \partial M \times [-h, 0]$.
private def sideStrip (M : Set (ℝ × ℝ)) (ε : ℝ) : Set Layer3 :=
  {X | ∃ y ∉ M, dist X.1 y < ε}

-- Zero boundary trace.
-- Zero boundary trace in the averaged sense:
-- $\varepsilon^{-1} \int_{\Omega \cap S_\varepsilon} |g| \to 0$ as $\varepsilon \to 0^+$. For
-- $g \in H^1(\Omega)$ and the strips $S_\varepsilon$ of a smooth boundary piece $\Gamma$, the
-- limit is $\int_\Gamma |\operatorname{tr} g| \, d\sigma$ up to a bounded positive factor, so this
-- says $\operatorname{tr} g = 0$ on $\Gamma$.
private def HasZeroTraceAlong (Ω : Set Layer3) (S : ℝ → Set Layer3) (g : Layer3 → ℝ) : Prop :=
  Tendsto (fun ε : ℝ => ε⁻¹ * ∫ X in Ω ∩ S ε, |g X|) (𝓝[>] 0) (𝓝 0)

-- Time-dependent layer field.
-- A time-dependent scalar field on the layer with candidate weak derivatives.
private structure LayerField where
  -- Field values. The field $f(t, X)$.
  val : ℝ → Layer3 → ℝ
  -- First derivatives. First spatial derivatives $\partial_i f(t, X)$, $i = x, y, z$.
  d : Fin 3 → ℝ → Layer3 → ℝ
  -- Second derivatives. Second spatial derivatives $\partial_j \partial_i f(t, X)$.
  dd : Fin 3 → Fin 3 → ℝ → Layer3 → ℝ
  -- Time derivative. The time derivative $\partial_t f(t, X)$.
  dt : ℝ → Layer3 → ℝ

-- Strong-solution regularity.
-- Strong-solution regularity on $[0, t_f]$:
-- $f \in C([0, t_f]; H^1(\Omega)) \cap L^2(0, t_f; H^2(\Omega))$ and
-- $\partial_t f \in L^2(0, t_f; L^2(\Omega))$, i.e. $f(t) \in H^1$ for every $t$ with
-- $t \mapsto (f(t), \nabla f(t))$ continuous in $L^2(\Omega)$; $\nabla f(t) \in H^1$ with the
-- supplied second weak derivatives for almost every $t$;
-- $f, \nabla f, \nabla^2 f, \partial_t f \in L^2((0, t_f) \times \Omega)$; and the supplied time
-- derivative is the weak time derivative of $f$ on $(0, t_f) \times \Omega$.
private def IsStrongRegularField (Ω : Set Layer3) (tf : ℝ) (F : LayerField) : Prop :=
  (∀ t ∈ Icc 0 tf, IsH1 Ω (F.val t) (fun i => F.d i t)) ∧
  (∀ t ∈ Icc 0 tf, Tendsto
      (fun s => ∫ X in Ω,
        ((F.val s X - F.val t X) ^ 2 + ∑ i : Fin 3, (F.d i s X - F.d i t X) ^ 2))
      (𝓝[Icc 0 tf] t) (𝓝 0)) ∧
  (∀ᵐ t ∂(volume.restrict (Ioo 0 tf)), ∀ i j : Fin 3,
      IsWeakDirDeriv Ω (layerDir j) (F.d i t) (F.dd i j t)) ∧
  IsSqIntegrable (volume.restrict (Ioo 0 tf ×ˢ Ω)) (fun z : ℝ × Layer3 => F.val z.1 z.2) ∧
  (∀ i : Fin 3,
    IsSqIntegrable (volume.restrict (Ioo 0 tf ×ˢ Ω)) (fun z : ℝ × Layer3 => F.d i z.1 z.2)) ∧
  (∀ i j : Fin 3, IsSqIntegrable (volume.restrict (Ioo 0 tf ×ˢ Ω))
    (fun z : ℝ × Layer3 => F.dd i j z.1 z.2)) ∧
  IsSqIntegrable (volume.restrict (Ioo 0 tf ×ˢ Ω)) (fun z : ℝ × Layer3 => F.dt z.1 z.2) ∧
  IsWeakDirDeriv (Ioo 0 tf ×ˢ Ω) ((1, 0) : ℝ × Layer3)
    (fun z : ℝ × Layer3 => F.val z.1 z.2) (fun z : ℝ × Layer3 => F.dt z.1 z.2)

-- Primitive-equation initial data.
-- Initial data $(v_0, T_0) = ((v_{0,1}, v_{0,2}), T_0)$ with candidate weak gradients.
private structure PrimitiveInitialData where
  -- First velocity component. The first horizontal velocity component $v_{0,1}$.
  v₁ : Layer3 → ℝ
  -- Second velocity component. The second horizontal velocity component $v_{0,2}$.
  v₂ : Layer3 → ℝ
  -- Initial temperature. The initial temperature $T_0$.
  θ : Layer3 → ℝ
  -- Gradient of the first component. The weak gradient of $v_{0,1}$.
  dv₁ : Fin 3 → Layer3 → ℝ
  -- Gradient of the second component. The weak gradient of $v_{0,2}$.
  dv₂ : Fin 3 → Layer3 → ℝ
  -- Temperature gradient. The weak gradient of $T_0$.
  dθ : Fin 3 → Layer3 → ℝ

-- Admissible initial data.
-- Admissible initial data: $v_0 \in H^1(\Omega)^2$, $T_0 \in H^1(\Omega)$,
-- $\nabla \cdot \int_{-h}^0 v_0 \, dz = 0$ almost everywhere in $M$, and $v_0 \cdot n = 0$ on
-- $\Gamma_s$ (with the outward normal direction $\nabla \varrho$ of $\partial M$).
private def IsAdmissibleInitialData (M : Set (ℝ × ℝ)) (ϱ : ℝ × ℝ → ℝ) (h : ℝ)
    (a : PrimitiveInitialData) : Prop :=
  IsH1 (layerDomain M h) a.v₁ a.dv₁ ∧ IsH1 (layerDomain M h) a.v₂ a.dv₂ ∧
  IsH1 (layerDomain M h) a.θ a.dθ ∧
  (∀ᵐ x ∂(volume.restrict M), ∫ ξ in (-h)..0, (a.dv₁ 0 (x, ξ) + a.dv₂ 1 (x, ξ)) = 0) ∧
  HasZeroTraceAlong (layerDomain M h) (sideStrip M)
    (fun X => pdx ϱ X.1 * a.v₁ X + pdy ϱ X.1 * a.v₂ X)

-- Squared initial-data distance.
-- The squared $H^1(\Omega)$ distance $\|v_0 - v_0'\|_{H^1}^2 + \|T_0 - T_0'\|_{H^1}^2$ between
-- two sets of initial data.
private def initialDataDistSq (Ω : Set Layer3) (a b : PrimitiveInitialData) : ℝ :=
  ∫ X in Ω, ((a.v₁ X - b.v₁ X) ^ 2 + (a.v₂ X - b.v₂ X) ^ 2 + (a.θ X - b.θ X) ^ 2 +
    ∑ i : Fin 3, ((a.dv₁ i X - b.dv₁ i X) ^ 2 + (a.dv₂ i X - b.dv₂ i X) ^ 2 +
      (a.dθ i X - b.dθ i X) ^ 2))

-- Diagnostic vertical velocity.
-- The vertical velocity
-- $w(t, x, y, z) = -\int_{-h}^z (\partial_x v_1 + \partial_y v_2)(t, x, y, \xi) \, d\xi$, so that
-- $\nabla \cdot v + \partial_z w = 0$ and $w = 0$ on $\Gamma_b$.
private def verticalVelocity (h : ℝ) (V₁ V₂ : LayerField) (t : ℝ) (X : Layer3) : ℝ :=
  -∫ ξ in (-h)..X.2, (V₁.d 0 t (X.1, ξ) + V₂.d 1 t (X.1, ξ))

-- First momentum residual.
-- The residual
-- $\partial_t v_1 + v_1 \partial_x v_1 + v_2 \partial_y v_1 + w \partial_z v_1 + \partial_x p -
-- f v_2 - \nu_h \Delta v_1 - \nu_v \partial_z^2 v_1$
-- of the first horizontal momentum equation, with $f = f_0 + \beta y$ and
-- $\Delta = \partial_x^2 + \partial_y^2$.
private def momentumResidual₁ (h νh νv f₀ β : ℝ) (V₁ V₂ : LayerField) (px : ℝ → Layer3 → ℝ)
    (t : ℝ) (X : Layer3) : ℝ :=
  V₁.dt t X + V₁.val t X * V₁.d 0 t X + V₂.val t X * V₁.d 1 t X +
    verticalVelocity h V₁ V₂ t X * V₁.d 2 t X + px t X - (f₀ + β * X.1.2) * V₂.val t X -
    νh * (V₁.dd 0 0 t X + V₁.dd 1 1 t X) - νv * V₁.dd 2 2 t X

-- Second momentum residual.
-- The residual
-- $\partial_t v_2 + v_1 \partial_x v_2 + v_2 \partial_y v_2 + w \partial_z v_2 + \partial_y p +
-- f v_1 - \nu_h \Delta v_2 - \nu_v \partial_z^2 v_2$
-- of the second horizontal momentum equation (here $f \, k \times v = (-f v_2, f v_1)$).
private def momentumResidual₂ (h νh νv f₀ β : ℝ) (V₁ V₂ : LayerField) (py : ℝ → Layer3 → ℝ)
    (t : ℝ) (X : Layer3) : ℝ :=
  V₂.dt t X + V₁.val t X * V₂.d 0 t X + V₂.val t X * V₂.d 1 t X +
    verticalVelocity h V₁ V₂ t X * V₂.d 2 t X + py t X + (f₀ + β * X.1.2) * V₁.val t X -
    νh * (V₂.dd 0 0 t X + V₂.dd 1 1 t X) - νv * V₂.dd 2 2 t X

-- Heat-equation residual.
-- The residual
-- $\partial_t T + v_1 \partial_x T + v_2 \partial_y T + w \partial_z T - \kappa_h \Delta T -
-- \kappa_v \partial_z^2 T - Q$ of the heat equation.
private def heatResidual (h κh κv : ℝ) (Q : Layer3 → ℝ) (V₁ V₂ Θ : LayerField) (t : ℝ)
    (X : Layer3) : ℝ :=
  Θ.dt t X + V₁.val t X * Θ.d 0 t X + V₂.val t X * Θ.d 1 t X +
    verticalVelocity h V₁ V₂ t X * Θ.d 2 t X - κh * (Θ.dd 0 0 t X + Θ.dd 1 1 t X) -
    κv * Θ.dd 2 2 t X - Q X

-- Primitive-equation boundary conditions.
-- The boundary conditions of the primitive equations at time $t$, in the trace sense:
-- $\partial_z v = 0$ and $\partial_z T + \alpha T = 0$ on $\Gamma_u$; $\partial_z v = 0$ and
-- $\partial_z T = 0$ on $\Gamma_b$; and on $\Gamma_s$, with the outward normal direction
-- $N = \nabla \varrho$ of $\partial M$: $v \cdot N = 0$, $(\partial_N v) \times N = 0$ (i.e.
-- $N_2 (N \cdot \nabla v_1) - N_1 (N \cdot \nabla v_2) = 0$) and $\partial_N T = 0$. ($w = 0$ on
-- $\Gamma_b$ holds by the definition of $w$; $w = 0$ on $\Gamma_u$ is the barotropic
-- constraint.)
private def PrimitiveBoundaryConditions (M : Set (ℝ × ℝ)) (ϱ : ℝ × ℝ → ℝ) (h α : ℝ)
    (V₁ V₂ Θ : LayerField) (t : ℝ) : Prop :=
  HasZeroTraceAlong (layerDomain M h) topStrip (V₁.d 2 t) ∧
  HasZeroTraceAlong (layerDomain M h) topStrip (V₂.d 2 t) ∧
  HasZeroTraceAlong (layerDomain M h) topStrip (fun X => Θ.d 2 t X + α * Θ.val t X) ∧
  HasZeroTraceAlong (layerDomain M h) (bottomStrip h) (V₁.d 2 t) ∧
  HasZeroTraceAlong (layerDomain M h) (bottomStrip h) (V₂.d 2 t) ∧
  HasZeroTraceAlong (layerDomain M h) (bottomStrip h) (Θ.d 2 t) ∧
  HasZeroTraceAlong (layerDomain M h) (sideStrip M)
    (fun X => pdx ϱ X.1 * V₁.val t X + pdy ϱ X.1 * V₂.val t X) ∧
  HasZeroTraceAlong (layerDomain M h) (sideStrip M)
    (fun X => pdy ϱ X.1 * (pdx ϱ X.1 * V₁.d 0 t X + pdy ϱ X.1 * V₁.d 1 t X) -
      pdx ϱ X.1 * (pdx ϱ X.1 * V₂.d 0 t X + pdy ϱ X.1 * V₂.d 1 t X)) ∧
  HasZeroTraceAlong (layerDomain M h) (sideStrip M)
    (fun X => pdx ϱ X.1 * Θ.d 0 t X + pdy ϱ X.1 * Θ.d 1 t X)

-- Strong solution of the primitive equations.
-- $(v, T) = ((v_1, v_2), T)$ is a strong solution on $[0, t_f]$ of the viscous primitive
-- equations in $\Omega = M \times (-h, 0)$ with initial data $(v_0, T_0)$: strong regularity of
-- each field; $v(0) = v_0$ and $T(0) = T_0$ almost everywhere; the constraint
-- $\int_{-h}^0 \nabla \cdot v \, dz = 0$ (i.e. $w = 0$ on $\Gamma_u$) and the boundary conditions
-- for almost every $t$; and a pressure $p$ with weak horizontal gradient $(p_x, p_y)$ and
-- hydrostatic balance $\partial_z p = -T$ such that both momentum equations and the heat equation
-- hold almost everywhere in $(0, t_f) \times \Omega$.
private def IsPrimitiveStrongSolution (M : Set (ℝ × ℝ)) (ϱ : ℝ × ℝ → ℝ) (h νh νv κh κv α f₀ β : ℝ)
    (Q : Layer3 → ℝ) (a : PrimitiveInitialData) (tf : ℝ) (V₁ V₂ Θ : LayerField) : Prop :=
  IsStrongRegularField (layerDomain M h) tf V₁ ∧
  IsStrongRegularField (layerDomain M h) tf V₂ ∧
  IsStrongRegularField (layerDomain M h) tf Θ ∧
  V₁.val 0 =ᵐ[volume.restrict (layerDomain M h)] a.v₁ ∧
  V₂.val 0 =ᵐ[volume.restrict (layerDomain M h)] a.v₂ ∧
  Θ.val 0 =ᵐ[volume.restrict (layerDomain M h)] a.θ ∧
  (∀ᵐ t ∂(volume.restrict (Ioo 0 tf)), (∀ᵐ x ∂(volume.restrict M),
      ∫ ξ in (-h)..0, (V₁.d 0 t (x, ξ) + V₂.d 1 t (x, ξ)) = 0) ∧
    PrimitiveBoundaryConditions M ϱ h α V₁ V₂ Θ t) ∧
  ∃ p px py : ℝ → Layer3 → ℝ,
    (∀ᵐ t ∂(volume.restrict (Ioo 0 tf)),
      IsWeakDirDeriv (layerDomain M h) (layerDir 0) (p t) (px t) ∧
      IsWeakDirDeriv (layerDomain M h) (layerDir 1) (p t) (py t) ∧
      IsWeakDirDeriv (layerDomain M h) (layerDir 2) (p t) (fun X => -Θ.val t X)) ∧
    ∀ᵐ z ∂(volume.restrict (Ioo 0 tf ×ˢ layerDomain M h)),
      momentumResidual₁ h νh νv f₀ β V₁ V₂ px z.1 z.2 = 0 ∧
      momentumResidual₂ h νh νv f₀ β V₁ V₂ py z.1 z.2 = 0 ∧
      heatResidual h κh κv Q V₁ V₂ Θ z.1 z.2 = 0

/-- **Cao–Titi global well-posedness theorem for the primitive equations.**
Points of the layer are $X = ((x, y), z)$, with coordinate directions $e_x, e_y, e_z$, and
integrals are for Lebesgue measure. Let $M \subseteq \mathbb{R}^2$ be connected and bounded,
with a function $\varrho$ of class $C^n$ for every $n$ such that $M = \{\varrho < 0\}$ and
$D\varrho \neq 0$ on $\{\varrho = 0\}$; write $N = (\partial_x \varrho, \partial_y \varrho)$
evaluated at $(x, y)$. Let $h > 0$, $\Omega = M \times (-h, 0)$, $\nu_h, \nu_v, \kappa_h,
\kappa_v, \alpha > 0$, $f_0, \beta \in \mathbb{R}$ and $f = f_0 + \beta y$.
A function is square integrable on a set if it is almost everywhere strongly measurable there
and its square is integrable there. On an open set $U$, $g$ is the weak derivative of $f$ in
direction $e$ if $f$ and $g$ are integrable on every compact subset of $U$ and $\int_U f\,
D\phi\, e = -\int_U g\, \phi$ for every $\phi$ of class $C^n$ for all $n$ with compact support
contained in $U$. A function $g$ is in $H^1(\Omega)$ with gradient $(g_x, g_y, g_z)$ if $g$,
$g_x$, $g_y$, $g_z$ are square integrable on $\Omega$ and $g_x, g_y, g_z$ are the weak
derivatives of $g$ on $\Omega$ in directions $e_x, e_y, e_z$. A function $g$ has zero trace
along a family of sets $S_\varepsilon$ if $\varepsilon^{-1} \int_{\Omega \cap S_\varepsilon} |g|
\to 0$ as $\varepsilon \to 0^+$. The top, bottom and side strips are $\{z > -\varepsilon\}$,
$\{z < -h + \varepsilon\}$ and the set of $X$ whose horizontal point $(x, y)$ has distance less
than $\varepsilon$, in the max metric of $\mathbb{R}^2$, from some point outside $M$.
Initial data are functions $v_{0,1}, v_{0,2}, T_0$ on the layer with supplied gradients. They
are admissible if $v_{0,1}, v_{0,2}, T_0 \in H^1(\Omega)$ with these gradients, $\int_{-h}^0
(\partial_x v_{0,1} + \partial_y v_{0,2})(x, y, \xi)\, d\xi = 0$ for almost every $(x, y) \in
M$, and $N \cdot (v_{0,1}, v_{0,2})$ has zero trace along the side strips. The squared distance
of two sets of initial data is the integral over $\Omega$ of the sum of the squared differences
of the three functions and of their nine supplied gradient components.
A layer field is a function $F(t, X)$ supplied with functions $F_i$ (first derivatives),
$F_{ij}$ (second derivatives) and $F_t$ (time derivative), $i, j \in \{x, y, z\}$. It is
strongly regular on $[0, t_f]$ if: for every $t \in [0, t_f]$, $F(t) \in H^1(\Omega)$ with
gradient $(F_i(t))$ and $\int_\Omega ((F(s) - F(t))^2 + \sum_i (F_i(s) - F_i(t))^2) \to 0$ as $s
\to t$ within $[0, t_f]$; for almost every $t \in (0, t_f)$, each $F_{ij}(t)$ is the weak
derivative of $F_i(t)$ on $\Omega$ in direction $e_j$; $F$, each $F_i$, each $F_{ij}$ and $F_t$
are square integrable on $(0, t_f) \times \Omega$; and $F_t$ is the weak derivative of $F$ on
$(0, t_f) \times \Omega$ in the time direction.
For layer fields $v_1, v_2$ put $w(t, X) = -\int_{-h}^z (\partial_x v_1 + \partial_y v_2)(t, x,
y, \xi)\, d\xi$. A strong solution on $[0, t_f]$ with initial data $a$ and source $Q$ is a
triple of layer fields $(v_1, v_2, T)$, each strongly regular on $[0, t_f]$, with $v_1(0) =
v_{0,1}$, $v_2(0) = v_{0,2}$ and $T(0) = T_0$ almost everywhere on $\Omega$, such that:
1.  for almost every $t \in (0, t_f)$: $\int_{-h}^0 (\partial_x v_1 + \partial_y v_2)(t, x, y,
   \xi)\, d\xi = 0$ for almost every $(x, y) \in M$; $\partial_z v_1$, $\partial_z v_2$ and
   $\partial_z T + \alpha T$ have zero trace along the top strips; $\partial_z v_1$, $\partial_z
   v_2$ and $\partial_z T$ have zero trace along the bottom strips; and $N \cdot (v_1, v_2)$,
   $N_2 (N \cdot \nabla v_1) - N_1 (N \cdot \nabla v_2)$ and $N \cdot \nabla T$ have zero trace
   along the side strips, with $\nabla$ the horizontal gradient;
2.  there are functions $p, p_x, p_y$ such that for almost every $t \in (0, t_f)$, $p_x(t)$,
   $p_y(t)$ and $-T(t)$ are the weak derivatives of $p(t)$ on $\Omega$ in directions $e_x$,
   $e_y$, $e_z$, and almost everywhere on $(0, t_f) \times \Omega$: $\partial_t v_1 + v_1
   \partial_x v_1 + v_2 \partial_y v_1 + w \partial_z v_1 + p_x - f v_2 - \nu_h (\partial_x^2 +
   \partial_y^2) v_1 - \nu_v \partial_z^2 v_1 = 0$, $\partial_t v_2 + v_1 \partial_x v_2 + v_2
   \partial_y v_2 + w \partial_z v_2 + p_y + f v_1 - \nu_h (\partial_x^2 + \partial_y^2) v_2 -
   \nu_v \partial_z^2 v_2 = 0$ and $\partial_t T + v_1 \partial_x T + v_2 \partial_y T + w
   \partial_z T - \kappa_h (\partial_x^2 + \partial_y^2) T - \kappa_v \partial_z^2 T - Q = 0$.

All derivatives of layer fields above are the supplied ones. Let $Q \in H^1(\Omega)$ for some
gradient, let $a$ be admissible initial data and $t_f > 0$. Then:
1.  a strong solution on $[0, t_f]$ with data $a$ and source $Q$ exists;
2.  for any two such strong solutions, $v_1(t)$, $v_2(t)$ and $T(t)$ agree almost everywhere on
   $\Omega$ for every $t \in [0, t_f]$;
3.  if $a_n$ are admissible initial data whose squared distance to $a$ tends to $0$, $(v_1^n,
   v_2^n, T^n)$ is a strong solution with data $a_n$ for each $n$, and $(v_1, v_2, T)$ is one
   with data $a$, then for every $\varepsilon > 0$, for all large $n$ and all $t \in [0, t_f]$,
   $\int_\Omega ((v_1^n - v_1)^2 + (v_2^n - v_2)^2 + (T^n - T)^2)(t) < \varepsilon$.

Sources:
-  C. Cao and E. S. Titi, Global well-posedness of the three-dimensional viscous primitive
  equations of large scale ocean and atmosphere dynamics, *Annals of Mathematics* 166(1) (2007),
  pp. 245–267, DOI: 10.4007/annals.2007.166.245, Theorem 1, pp. 249–266 (not read; unverified).
-  J.-L. Lions, R. Temam and S. Wang, New formulations of the primitive equations of atmosphere
  and applications, *Nonlinearity* 5(2) (1992), pp. 237–288, DOI: 10.1088/0951-7715/5/2/001,
  Sections 2–3 (not read; unverified).
-  I. Kukavica and M. Ziane, On the regularity of the primitive equations of the ocean,
  *Nonlinearity* 20(12) (2007), pp. 2739–2753, DOI: 10.1088/0951-7715/20/12/001, Theorem 1.1
  (not read; unverified). -/
public theorem_wanted cao_titi_primitive_equations_well_posedness
    (M : Set (ℝ × ℝ)) (ϱ : ℝ × ℝ → ℝ) (hMc : IsConnected M) (hMb : Bornology.IsBounded M)
    (hϱ : IsDefiningFunction M ϱ) (h : ℝ) (hh : 0 < h)
    (νh νv κh κv α : ℝ) (hνh : 0 < νh) (hνv : 0 < νv) (hκh : 0 < κh) (hκv : 0 < κv)
    (hα : 0 < α) (f₀ β : ℝ) (Q : Layer3 → ℝ)
    (hQ : ∃ dQ : Fin 3 → Layer3 → ℝ, IsH1 (layerDomain M h) Q dQ)
    (a : PrimitiveInitialData) (ha : IsAdmissibleInitialData M ϱ h a)
    (tf : ℝ) (htf : 0 < tf) :
    (∃ V₁ V₂ Θ : LayerField,
      IsPrimitiveStrongSolution M ϱ h νh νv κh κv α f₀ β Q a tf V₁ V₂ Θ) ∧
    (∀ V₁ V₂ Θ V₁' V₂' Θ' : LayerField,
      IsPrimitiveStrongSolution M ϱ h νh νv κh κv α f₀ β Q a tf V₁ V₂ Θ →
      IsPrimitiveStrongSolution M ϱ h νh νv κh κv α f₀ β Q a tf V₁' V₂' Θ' →
      ∀ t ∈ Icc 0 tf,
        V₁.val t =ᵐ[volume.restrict (layerDomain M h)] V₁'.val t ∧
        V₂.val t =ᵐ[volume.restrict (layerDomain M h)] V₂'.val t ∧
        Θ.val t =ᵐ[volume.restrict (layerDomain M h)] Θ'.val t) ∧
    (∀ (an : ℕ → PrimitiveInitialData) (V₁n V₂n Θn : ℕ → LayerField)
        (V₁ V₂ Θ : LayerField),
      (∀ n, IsAdmissibleInitialData M ϱ h (an n)) →
      Tendsto (fun n => initialDataDistSq (layerDomain M h) (an n) a) atTop (𝓝 0) →
      (∀ n, IsPrimitiveStrongSolution M ϱ h νh νv κh κv α f₀ β Q (an n) tf
        (V₁n n) (V₂n n) (Θn n)) →
      IsPrimitiveStrongSolution M ϱ h νh νv κh κv α f₀ β Q a tf V₁ V₂ Θ →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 tf,
        ∫ X in layerDomain M h, (((V₁n n).val t X - V₁.val t X) ^ 2 +
          ((V₂n n).val t X - V₂.val t X) ^ 2 + ((Θn n).val t X - Θ.val t X) ^ 2) < ε)

end

end WantedExt.EarthScience.NonlinearGFDStabilityPrimitiveEqsWanted
