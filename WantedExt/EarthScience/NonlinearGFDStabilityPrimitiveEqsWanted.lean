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

Formal target statements for two results on large-scale geophysical flows:

1. **Arnol'd's first and second nonlinear stability theorems** (Arnol'd 1965, 1966): a steady
   two-dimensional Euler or equivalent-barotropic quasi-geostrophic flow with `ψ_s = Φ(q_s)`
   and `Φ'` bounded away from zero, positive or sufficiently negative, is Lyapunov stable in an
   energy–enstrophy norm.
2. **Cao–Titi global well-posedness of the 3D viscous primitive equations** (Cao and Titi
   2007): unique global strong solutions for arbitrary `H¹` initial data.

The plane is modelled as `ℝ × ℝ` and the layer as `(ℝ × ℝ) × ℝ`, with Lebesgue (product)
measure. Partial derivatives are written in coordinates; no norm of these product spaces enters
a statement except in comparable boundary strips. Sobolev regularity is encoded by explicit
weak-derivative witnesses (`IsWeakDirDeriv`), and boundary traces of `H¹` functions by the
averaged-strip characterization `HasZeroTraceAlong`.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology

namespace WantedExt.EarthScience.NonlinearGFDStabilityPrimitiveEqsWanted

noncomputable section

/-! ### Plane calculus and domains -/

/-- **Partial derivative in the first coordinate.**
The partial derivative $\partial_x f(x) = Df(x)(1, 0)$ of a scalar field $f$ on the plane
$\mathbb{R}^2$. -/
def pdx (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ f x (1, 0)

/-- **Partial derivative in the second coordinate.**
The partial derivative $\partial_y f(x) = Df(x)(0, 1)$ of a scalar field $f$ on the plane
$\mathbb{R}^2$. -/
def pdy (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ f x (0, 1)

/-- **Planar Laplacian.**
The Laplacian $\Delta f = \partial_x^2 f + \partial_y^2 f$ of a scalar field $f$ on the plane. -/
def lap2 (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  pdx (pdx f) x + pdy (pdy f) x

/-- **Squared planar gradient.**
The squared Euclidean gradient $|\nabla f|^2 = (\partial_x f)^2 + (\partial_y f)^2$ on the
plane. -/
def gradSq2 (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  pdx f x ^ 2 + pdy f x ^ 2

/-- **Smooth defining function.**
$\varrho$ is a $C^\infty$ defining function of the plane domain $D$: $\varrho \in C^k$ for every
$k \in \mathbb{N}$, $D = \{\varrho < 0\}$, and $\nabla \varrho \neq 0$ on $\{\varrho = 0\}$ (so
$\partial D = \{\varrho = 0\}$ is a $C^\infty$ curve with outward normal
$\nabla \varrho / |\nabla \varrho|$). -/
def IsDefiningFunction (D : Set (ℝ × ℝ)) (ϱ : ℝ × ℝ → ℝ) : Prop :=
  (∀ n : ℕ, ContDiff ℝ n ϱ) ∧ D = {x | ϱ x < 0} ∧ ∀ x, ϱ x = 0 → fderiv ℝ ϱ x ≠ 0

/-- **Smooth bounded plane domain.**
A bounded plane domain (connected open set) with $C^\infty$ boundary. -/
def IsSmoothBoundedPlaneDomain (D : Set (ℝ × ℝ)) : Prop :=
  IsConnected D ∧ Bornology.IsBounded D ∧ ∃ ϱ : ℝ × ℝ → ℝ, IsDefiningFunction D ϱ

/-- **Dirichlet Rayleigh quotients.**
The Rayleigh quotients $\int |\nabla \phi|^2 / \int \phi^2$ of nonzero $C^1$ functions $\phi$
with compact support in $D$. -/
def dirichletRayleighQuotients (D : Set (ℝ × ℝ)) : Set ℝ :=
  {r | ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D ∧ φ ≠ 0 ∧
    r = (∫ x, gradSq2 φ x) / ∫ x, φ x ^ 2}

/-- **First Dirichlet eigenvalue.**
The smallest eigenvalue $\lambda_1$ of $-\Delta$ on $D$ with homogeneous Dirichlet boundary
condition, by its variational characterization
$\lambda_1 = \inf \{\int |\nabla \phi|^2 / \int \phi^2 : \phi \in C^1_c(D), \phi \neq 0\}$. -/
def dirichletFirstEigenvalue (D : Set (ℝ × ℝ)) : ℝ :=
  sInf (dirichletRayleighQuotients D)

/-! ### Arnol'd stability -/

/-- **Classical quasi-geostrophic solution.**
A classical solution on $[0, T)$ of $\partial_t q + u \cdot \nabla q = 0$,
$q = \Delta \psi - \kappa^2 \psi + b$, $u = (-\partial_y \psi, \partial_x \psi)$, in $D$:
$\psi$ is jointly $C^1$ on $[0, T) \times \bar D$ and $\psi(\cdot, t) \in C^2(\bar D)$ with
$\psi(\cdot, t) = 0$ on $\partial D$; $q \in C^1([0, T) \times \bar D)$; and the relation and
evolution equation hold (evolution for $0 < t < T$, one-sided at $t = 0$ by continuity), in $D$
and hence on $\bar D$. -/
def IsClassicalQGSolution (D : Set (ℝ × ℝ)) (κ : ℝ) (b : ℝ × ℝ → ℝ) (T : ℝ)
    (ψ q : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => ψ z.1 z.2) (Ico 0 T ×ˢ closure D) ∧
  (∀ t ∈ Ico 0 T, ContDiffOn ℝ 2 (ψ t) (closure D)) ∧
  (∀ t ∈ Ico 0 T, ∀ x ∈ frontier D, ψ t x = 0) ∧
  ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => q z.1 z.2) (Ico 0 T ×ˢ closure D) ∧
  (∀ t ∈ Ico 0 T, ∀ x ∈ D, q t x = lap2 (ψ t) x - κ ^ 2 * ψ t x + b x) ∧
  ∀ t ∈ Ioo 0 T, ∀ x ∈ D,
    deriv (fun τ => q τ x) t - pdy (ψ t) x * pdx (q t) x + pdx (ψ t) x * pdy (q t) x = 0

/-- **Perturbation energy.**
The perturbation energy $E(t) = \int_D (|\nabla \psi'|^2 + \kappa^2 \psi'^2)$, where
$\psi' = \psi(\cdot, t) - \psi_s$. -/
def perturbationEnergy (D : Set (ℝ × ℝ)) (κ : ℝ) (ψ : ℝ → ℝ × ℝ → ℝ) (ψs : ℝ × ℝ → ℝ)
    (t : ℝ) : ℝ :=
  ∫ x in D, (gradSq2 (fun y => ψ t y - ψs y) x + κ ^ 2 * (ψ t x - ψs x) ^ 2)

/-- **Perturbation enstrophy.**
The perturbation enstrophy $Z(t) = \int_D q'^2$, where $q' = q(\cdot, t) - q_s$. -/
def perturbationEnstrophy (D : Set (ℝ × ℝ)) (q : ℝ → ℝ × ℝ → ℝ) (qs : ℝ × ℝ → ℝ) (t : ℝ) :
    ℝ :=
  ∫ x in D, (q t x - qs x) ^ 2

/-- **Arnol'd's first and second nonlinear stability theorems.**
Let $D \subset \mathbb{R}^2$ be a bounded simply connected domain with $C^\infty$ boundary,
$\lambda_1 > 0$ the first Dirichlet eigenvalue of $-\Delta$ on $D$, $\kappa \ge 0$, and
$b \in C^1(\bar D)$. Let $\psi_s \in C^2(\bar D)$ with $\psi_s = 0$ on $\partial D$,
$q_s = \Delta \psi_s - \kappa^2 \psi_s + b \in C^1(\bar D)$, and $\psi_s = \Phi(q_s)$ on
$\bar D$ for some $\Phi \in C^1(\mathbb{R})$. For a classical solution $(\psi, q)$ on $[0, T)$ of
$\partial_t q + u \cdot \nabla q = 0$ (the 2D Euler equation in vorticity form when
$\kappa = 0$, $b = 0$; the equivalent-barotropic QG equation in general), with $E$ and $Z$ the
perturbation energy and enstrophy:
(a) if $0 < c \le \Phi' \le C$ on $\mathbb{R}$, then $E(t) + c Z(t) \le E(0) + C Z(0)$ for all
$t \in [0, T)$;
(b) if $C \ge c > (\lambda_1 + \kappa^2)^{-1}$ and $c \le -\Phi' \le C$ on $\mathbb{R}$, then
$(c - (\lambda_1 + \kappa^2)^{-1}) Z(t) \le C Z(0)$ for all $t \in [0, T)$.
Solutions on $[0, \infty)$ are covered by applying the statement on every $[0, T)$.

Sources: V. I. Arnol'd, *Conditions for nonlinear stability of stationary plane curvilinear
flows of an ideal fluid*, Doklady Akademii Nauk SSSR 162 (1965); V. I. Arnol'd, *On an a
priori estimate in the theory of hydrodynamical stability*, Izvestiya Vysshikh Uchebnykh
Zavedenii, Matematika (1966); D. D. Holm, J. E. Marsden, T. Ratiu and A. Weinstein,
*Nonlinear stability of fluid and plasma equilibria*, Physics Reports 123 (1985);
M. E. McIntyre and T. G. Shepherd, Journal of Fluid Mechanics 181 (1987); V. I. Arnold and
B. A. Khesin, *Topological Methods in Hydrodynamics*, Springer (1998). -/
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

/-- **Layer points.**
Points $X = ((x, y), z)$ of the layer $\mathbb{R}^2 \times \mathbb{R}$. -/
abbrev Layer3 : Type := (ℝ × ℝ) × ℝ

/-- **Layer coordinate directions.**
The coordinate directions $e_x = ((1, 0), 0)$, $e_y = ((0, 1), 0)$ and $e_z = ((0, 0), 1)$ of
the layer, indexed by $0, 1, 2$. -/
def layerDir : Fin 3 → Layer3 :=
  ![((1, 0), 0), ((0, 1), 0), ((0, 0), 1)]

/-- **Ocean layer.**
The ocean layer $\Omega = M \times (-h, 0)$. -/
def layerDomain (M : Set (ℝ × ℝ)) (h : ℝ) : Set Layer3 :=
  M ×ˢ Ioo (-h) 0

/-- **Square integrability.**
$f$ is square integrable for $\mu$: it is almost everywhere strongly measurable and
$\int f^2 \, d\mu < \infty$. -/
def IsSqIntegrable {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) : Prop :=
  AEStronglyMeasurable f μ ∧ Integrable (fun x => f x ^ 2) μ

/-- **Test function.**
A test function on an open set $U$: of class $C^k$ for every $k \in \mathbb{N}$ and compactly
supported in $U$. -/
def IsTestFunction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set E)
    (φ : E → ℝ) : Prop :=
  (∀ n : ℕ, ContDiff ℝ n φ) ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-- **Directional weak derivative.**
$g$ is the weak derivative of $f$ in direction $e$ on $U$: $f$ and $g$ are integrable on every
compact subset of $U$, and $\int_U f \, \partial_e \phi = -\int_U g \, \phi$ for every test
function $\phi$ on $U$. -/
def IsWeakDirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    (U : Set E) (e : E) (f g : E → ℝ) : Prop :=
  (∀ K ⊆ U, IsCompact K → IntegrableOn f K ∧ IntegrableOn g K) ∧
    ∀ φ : E → ℝ, IsTestFunction U φ →
      ∫ x in U, f x * fderiv ℝ φ x e = -∫ x in U, g x * φ x

/-- **First-order Sobolev regularity.**
$g \in H^1(\Omega)$ with weak gradient
$(\partial_x g, \partial_y g, \partial_z g) \in L^2(\Omega)^3$, given by the three supplied
component functions. -/
def IsH1 (Ω : Set Layer3) (g : Layer3 → ℝ) (dg : Fin 3 → Layer3 → ℝ) : Prop :=
  IsSqIntegrable (volume.restrict Ω) g ∧ ∀ i : Fin 3,
    IsSqIntegrable (volume.restrict Ω) (dg i) ∧ IsWeakDirDeriv Ω (layerDir i) g (dg i)

/-- **Top boundary strip.**
The strip $\{z > -\varepsilon\}$ near the top boundary $\Gamma_u = M \times \{0\}$. -/
def topStrip (ε : ℝ) : Set Layer3 :=
  {X | -ε < X.2}

/-- **Bottom boundary strip.**
The strip $\{z < -h + \varepsilon\}$ near the bottom boundary $\Gamma_b = M \times \{-h\}$. -/
def bottomStrip (h ε : ℝ) : Set Layer3 :=
  {X | X.2 < -h + ε}

/-- **Side boundary strip.**
The strip $\{((x, y), z) : \operatorname{dist}((x, y), \mathbb{R}^2 \setminus M) < \varepsilon\}$
near the side boundary $\Gamma_s = \partial M \times [-h, 0]$. -/
def sideStrip (M : Set (ℝ × ℝ)) (ε : ℝ) : Set Layer3 :=
  {X | ∃ y ∉ M, dist X.1 y < ε}

/-- **Zero boundary trace.**
Zero boundary trace in the averaged sense:
$\varepsilon^{-1} \int_{\Omega \cap S_\varepsilon} |g| \to 0$ as $\varepsilon \to 0^+$. For
$g \in H^1(\Omega)$ and the strips $S_\varepsilon$ of a smooth boundary piece $\Gamma$, the
limit is $\int_\Gamma |\operatorname{tr} g| \, d\sigma$ up to a bounded positive factor, so this
says $\operatorname{tr} g = 0$ on $\Gamma$. -/
def HasZeroTraceAlong (Ω : Set Layer3) (S : ℝ → Set Layer3) (g : Layer3 → ℝ) : Prop :=
  Tendsto (fun ε : ℝ => ε⁻¹ * ∫ X in Ω ∩ S ε, |g X|) (𝓝[>] 0) (𝓝 0)

/-- **Time-dependent layer field.**
A time-dependent scalar field on the layer with candidate weak derivatives. -/
structure LayerField where
  /-- **Field values.** The field $f(t, X)$. -/
  val : ℝ → Layer3 → ℝ
  /-- **First derivatives.** First spatial derivatives $\partial_i f(t, X)$, $i = x, y, z$. -/
  d : Fin 3 → ℝ → Layer3 → ℝ
  /-- **Second derivatives.** Second spatial derivatives $\partial_j \partial_i f(t, X)$. -/
  dd : Fin 3 → Fin 3 → ℝ → Layer3 → ℝ
  /-- **Time derivative.** The time derivative $\partial_t f(t, X)$. -/
  dt : ℝ → Layer3 → ℝ

/-- **Strong-solution regularity.**
Strong-solution regularity on $[0, t_f]$:
$f \in C([0, t_f]; H^1(\Omega)) \cap L^2(0, t_f; H^2(\Omega))$ and
$\partial_t f \in L^2(0, t_f; L^2(\Omega))$, i.e. $f(t) \in H^1$ for every $t$ with
$t \mapsto (f(t), \nabla f(t))$ continuous in $L^2(\Omega)$; $\nabla f(t) \in H^1$ with the
supplied second weak derivatives for almost every $t$;
$f, \nabla f, \nabla^2 f, \partial_t f \in L^2((0, t_f) \times \Omega)$; and the supplied time
derivative is the weak time derivative of $f$ on $(0, t_f) \times \Omega$. -/
def IsStrongRegularField (Ω : Set Layer3) (tf : ℝ) (F : LayerField) : Prop :=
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

/-- **Primitive-equation initial data.**
Initial data $(v_0, T_0) = ((v_{0,1}, v_{0,2}), T_0)$ with candidate weak gradients. -/
structure PrimitiveInitialData where
  /-- **First velocity component.** The first horizontal velocity component $v_{0,1}$. -/
  v₁ : Layer3 → ℝ
  /-- **Second velocity component.** The second horizontal velocity component $v_{0,2}$. -/
  v₂ : Layer3 → ℝ
  /-- **Initial temperature.** The initial temperature $T_0$. -/
  θ : Layer3 → ℝ
  /-- **Gradient of the first component.** The weak gradient of $v_{0,1}$. -/
  dv₁ : Fin 3 → Layer3 → ℝ
  /-- **Gradient of the second component.** The weak gradient of $v_{0,2}$. -/
  dv₂ : Fin 3 → Layer3 → ℝ
  /-- **Temperature gradient.** The weak gradient of $T_0$. -/
  dθ : Fin 3 → Layer3 → ℝ

/-- **Admissible initial data.**
Admissible initial data: $v_0 \in H^1(\Omega)^2$, $T_0 \in H^1(\Omega)$,
$\nabla \cdot \int_{-h}^0 v_0 \, dz = 0$ almost everywhere in $M$, and $v_0 \cdot n = 0$ on
$\Gamma_s$ (with the outward normal direction $\nabla \varrho$ of $\partial M$). -/
def IsAdmissibleInitialData (M : Set (ℝ × ℝ)) (ϱ : ℝ × ℝ → ℝ) (h : ℝ)
    (a : PrimitiveInitialData) : Prop :=
  IsH1 (layerDomain M h) a.v₁ a.dv₁ ∧ IsH1 (layerDomain M h) a.v₂ a.dv₂ ∧
  IsH1 (layerDomain M h) a.θ a.dθ ∧
  (∀ᵐ x ∂(volume.restrict M), ∫ ξ in (-h)..0, (a.dv₁ 0 (x, ξ) + a.dv₂ 1 (x, ξ)) = 0) ∧
  HasZeroTraceAlong (layerDomain M h) (sideStrip M)
    (fun X => pdx ϱ X.1 * a.v₁ X + pdy ϱ X.1 * a.v₂ X)

/-- **Squared initial-data distance.**
The squared $H^1(\Omega)$ distance $\|v_0 - v_0'\|_{H^1}^2 + \|T_0 - T_0'\|_{H^1}^2$ between
two sets of initial data. -/
def initialDataDistSq (Ω : Set Layer3) (a b : PrimitiveInitialData) : ℝ :=
  ∫ X in Ω, ((a.v₁ X - b.v₁ X) ^ 2 + (a.v₂ X - b.v₂ X) ^ 2 + (a.θ X - b.θ X) ^ 2 +
    ∑ i : Fin 3, ((a.dv₁ i X - b.dv₁ i X) ^ 2 + (a.dv₂ i X - b.dv₂ i X) ^ 2 +
      (a.dθ i X - b.dθ i X) ^ 2))

/-- **Diagnostic vertical velocity.**
The vertical velocity
$w(t, x, y, z) = -\int_{-h}^z (\partial_x v_1 + \partial_y v_2)(t, x, y, \xi) \, d\xi$, so that
$\nabla \cdot v + \partial_z w = 0$ and $w = 0$ on $\Gamma_b$. -/
def verticalVelocity (h : ℝ) (V₁ V₂ : LayerField) (t : ℝ) (X : Layer3) : ℝ :=
  -∫ ξ in (-h)..X.2, (V₁.d 0 t (X.1, ξ) + V₂.d 1 t (X.1, ξ))

/-- **First momentum residual.**
The residual
$\partial_t v_1 + v_1 \partial_x v_1 + v_2 \partial_y v_1 + w \partial_z v_1 + \partial_x p -
f v_2 - \nu_h \Delta v_1 - \nu_v \partial_z^2 v_1$
of the first horizontal momentum equation, with $f = f_0 + \beta y$ and
$\Delta = \partial_x^2 + \partial_y^2$. -/
def momentumResidual₁ (h νh νv f₀ β : ℝ) (V₁ V₂ : LayerField) (px : ℝ → Layer3 → ℝ)
    (t : ℝ) (X : Layer3) : ℝ :=
  V₁.dt t X + V₁.val t X * V₁.d 0 t X + V₂.val t X * V₁.d 1 t X +
    verticalVelocity h V₁ V₂ t X * V₁.d 2 t X + px t X - (f₀ + β * X.1.2) * V₂.val t X -
    νh * (V₁.dd 0 0 t X + V₁.dd 1 1 t X) - νv * V₁.dd 2 2 t X

/-- **Second momentum residual.**
The residual
$\partial_t v_2 + v_1 \partial_x v_2 + v_2 \partial_y v_2 + w \partial_z v_2 + \partial_y p +
f v_1 - \nu_h \Delta v_2 - \nu_v \partial_z^2 v_2$
of the second horizontal momentum equation (here $f \, k \times v = (-f v_2, f v_1)$). -/
def momentumResidual₂ (h νh νv f₀ β : ℝ) (V₁ V₂ : LayerField) (py : ℝ → Layer3 → ℝ)
    (t : ℝ) (X : Layer3) : ℝ :=
  V₂.dt t X + V₁.val t X * V₂.d 0 t X + V₂.val t X * V₂.d 1 t X +
    verticalVelocity h V₁ V₂ t X * V₂.d 2 t X + py t X + (f₀ + β * X.1.2) * V₁.val t X -
    νh * (V₂.dd 0 0 t X + V₂.dd 1 1 t X) - νv * V₂.dd 2 2 t X

/-- **Heat-equation residual.**
The residual
$\partial_t T + v_1 \partial_x T + v_2 \partial_y T + w \partial_z T - \kappa_h \Delta T -
\kappa_v \partial_z^2 T - Q$ of the heat equation. -/
def heatResidual (h κh κv : ℝ) (Q : Layer3 → ℝ) (V₁ V₂ Θ : LayerField) (t : ℝ)
    (X : Layer3) : ℝ :=
  Θ.dt t X + V₁.val t X * Θ.d 0 t X + V₂.val t X * Θ.d 1 t X +
    verticalVelocity h V₁ V₂ t X * Θ.d 2 t X - κh * (Θ.dd 0 0 t X + Θ.dd 1 1 t X) -
    κv * Θ.dd 2 2 t X - Q X

/-- **Primitive-equation boundary conditions.**
The boundary conditions of the primitive equations at time $t$, in the trace sense:
$\partial_z v = 0$ and $\partial_z T + \alpha T = 0$ on $\Gamma_u$; $\partial_z v = 0$ and
$\partial_z T = 0$ on $\Gamma_b$; and on $\Gamma_s$, with the outward normal direction
$N = \nabla \varrho$ of $\partial M$: $v \cdot N = 0$, $(\partial_N v) \times N = 0$ (i.e.
$N_2 (N \cdot \nabla v_1) - N_1 (N \cdot \nabla v_2) = 0$) and $\partial_N T = 0$. ($w = 0$ on
$\Gamma_b$ holds by the definition of $w$; $w = 0$ on $\Gamma_u$ is the barotropic
constraint.) -/
def PrimitiveBoundaryConditions (M : Set (ℝ × ℝ)) (ϱ : ℝ × ℝ → ℝ) (h α : ℝ)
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

/-- **Strong solution of the primitive equations.**
$(v, T) = ((v_1, v_2), T)$ is a strong solution on $[0, t_f]$ of the viscous primitive
equations in $\Omega = M \times (-h, 0)$ with initial data $(v_0, T_0)$: strong regularity of
each field; $v(0) = v_0$ and $T(0) = T_0$ almost everywhere; the constraint
$\int_{-h}^0 \nabla \cdot v \, dz = 0$ (i.e. $w = 0$ on $\Gamma_u$) and the boundary conditions
for almost every $t$; and a pressure $p$ with weak horizontal gradient $(p_x, p_y)$ and
hydrostatic balance $\partial_z p = -T$ such that both momentum equations and the heat equation
hold almost everywhere in $(0, t_f) \times \Omega$. -/
def IsPrimitiveStrongSolution (M : Set (ℝ × ℝ)) (ϱ : ℝ × ℝ → ℝ) (h νh νv κh κv α f₀ β : ℝ)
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
Let $M \subset \mathbb{R}^2$ be a bounded domain with smooth boundary (defining function
$\varrho$), $h > 0$, $\Omega = M \times (-h, 0)$, positive constants
$\nu_h, \nu_v, \kappa_h, \kappa_v, \alpha$, real $f_0, \beta$ with $f = f_0 + \beta y$, and
$Q \in H^1(\Omega)$. Consider the viscous primitive equations (nondimensional form of Cao and
Titi, hydrostatic balance $\partial_z p + T = 0$)
$\partial_t v + (v \cdot \nabla) v + w \partial_z v + \nabla p + f \, k \times v - \nu_h \Delta v -
\nu_v \partial_z^2 v = 0$, $\partial_z p + T = 0$, $\nabla \cdot v + \partial_z w = 0$, and
$\partial_t T + v \cdot \nabla T + w \partial_z T - \kappa_h \Delta T - \kappa_v \partial_z^2 T =
Q$, with $\partial_z v = 0$, $w = 0$, $\partial_z T + \alpha T = 0$ on $\Gamma_u$;
$\partial_z v = 0$, $w = 0$, $\partial_z T = 0$ on $\Gamma_b$; and $v \cdot n = 0$,
$\partial_n v \times n = 0$, $\partial_n T = 0$ on $\Gamma_s$. Let $v_0 \in H^1(\Omega)^2$ with
$\nabla \cdot \int_{-h}^0 v_0 \, dz = 0$ in $M$ and $v_0 \cdot n = 0$ on $\Gamma_s$, and
$T_0 \in H^1(\Omega)$. Then for every $t_f > 0$:
1. there exists a strong solution on $[0, t_f]$
   ($v, T \in C([0, t_f]; H^1) \cap L^2(0, t_f; H^2)$,
   $\partial_t v, \partial_t T \in L^2(0, t_f; L^2)$, with diagnostic $w$ and a pressure $p$,
   satisfying the system almost everywhere and the boundary and initial conditions in the
   trace sense);
2. it is unique: two strong solutions agree almost everywhere in $\Omega$ at every
   $t \in [0, t_f]$;
3. it depends continuously on the initial data: if $H^1$-admissible data converge in $H^1$,
   the corresponding strong solutions converge in $C([0, t_f]; L^2(\Omega))$.

Sources: C. Cao and E. S. Titi, *Global well-posedness of the three-dimensional viscous
primitive equations of large scale ocean and atmosphere dynamics*, Annals of Mathematics 166
(2007); J.-L. Lions, R. Temam and S. Wang, *New formulations of the primitive equations of
atmosphere and applications* and *On the equations of the large-scale ocean*, Nonlinearity 5
(1992); G. M. Kobelkov, Comptes Rendus Mathématique 343 (2006); I. Kukavica and M. Ziane,
*On the regularity of the primitive equations of the ocean*, Nonlinearity 20 (2007);
G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press
(2017). -/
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
