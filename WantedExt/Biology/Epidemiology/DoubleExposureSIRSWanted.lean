/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Degenerate Bogdanov–Takens bifurcation in the SIRS model with double-exposure incidence

The SIRS model with incidence `β (1 + ν I) I S`, where the term `β ν I² S` counts infections
that need a double exposure, reduces on its attracting invariant plane to a planar system with
parameters `(p, A, R₀, q)`. Lu, Gao, Huang and Wang classified its equilibria and showed that
its unique positive equilibrium at the critical value `R₀ = R₀*` is a saddle-node or a cusp of
codimension 2 or 3, and that the codimension-3 cusp is unfolded within the model.

Source: M. Lu, D. Gao, J. Huang and H. Wang, "Relative prevalence-based dispersal in an
epidemic patch model", Journal of Mathematical Biology 86 (2023), article 52,
https://doi.org/10.1007/s00285-023-01887-8, Section 2: Lemmas 2.1–2.2, Table 1, Remark 2.3,
Theorems 2.5 and 2.7.
-/

@[expose] public noncomputable section

open Filter Set Matrix
open scoped Topology

namespace WantedExt.Biology.Epidemiology.DoubleExposureSIRSWanted

/-- Points `(I, R)` of the reduced planar system, with the sup norm. -/
abbrev Plane := Fin 2 → ℝ

/-- The SIRS vector field with double-exposure incidence, on states $(S, I, R)$:
$$\dot S = b - dS - \beta(1 + \nu I) I S + \gamma_R R,\quad
  \dot I = \beta(1 + \nu I) I S - (d + \alpha) I,\quad
  \dot R = \alpha I - (d + \gamma_R) R,$$
with recruitment $b$, natural death rate $d$, transmission rate $\beta$, double-exposure
coefficient $\nu$, recovery rate $\alpha$ and loss-of-immunity rate $\gamma_R$. Source: Lu,
Gao, Huang and Wang, J. Math. Biol. 86 (2023), system (1.5) and Lemma 2.1. -/
def sirsField (b d β ν α γR : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![b - d * x 0 - β * (1 + ν * x 1) * x 1 * x 0 + γR * x 2,
    β * (1 + ν * x 1) * x 1 * x 0 - (d + α) * x 1,
    α * x 1 - (d + γR) * x 2]

/-- The reduced planar vector field
$$\dot I = I(1 + pI)(A - I - R) - \frac{A}{\mathcal R_0} I, \qquad \dot R = qI - R$$
of the SIRS model on its invariant plane, after rescaling. Source: Lu, Gao, Huang and Wang,
J. Math. Biol. 86 (2023), system (2.2). -/
def reducedField (p A R₀ q : ℝ) (z : Plane) : Plane :=
  ![z 0 * (1 + p * z 0) * (A - z 0 - z 1) - A / R₀ * z 0, q * z 0 - z 1]

/-- The critical value $\mathcal R_0^* = 4Ap(1 + q)/(1 + q + Ap)^2$ at which the two positive
equilibria of the reduced system merge. Source: Lu, Gao, Huang and Wang, J. Math. Biol. 86
(2023), (2.7). -/
def criticalR0 (p A q : ℝ) : ℝ :=
  4 * A * p * (1 + q) / (1 + q + A * p) ^ 2

/-- The critical value $A^* = (q + 1)\sqrt{4p + q}/(p\sqrt q)$ at which the merged positive
equilibrium has a nilpotent linearization. Source: Lu, Gao, Huang and Wang, J. Math. Biol. 86
(2023), (2.12). -/
def criticalA (p q : ℝ) : ℝ :=
  (q + 1) * Real.sqrt (4 * p + q) / (p * Real.sqrt q)

/-- The critical value $p^* = (q^3 + 2q^2)/4$ at which the cusp has codimension 3. Source: Lu,
Gao, Huang and Wang, J. Math. Biol. 86 (2023), (2.12). -/
def criticalP (q : ℝ) : ℝ :=
  (q ^ 3 + 2 * q ^ 2) / 4

/-- The Jacobian matrix of a planar vector field `F` at `z`, in the standard coordinates:
its $(i, j)$ entry is $\partial F_i / \partial z_j$. -/
def jacobian (F : Plane → Plane) (z : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => fderiv ℝ F z (Pi.single j 1) i

/-- The closed first quadrant $\{(I, R) : I \ge 0,\ R \ge 0\}$. -/
def closedQuadrant : Set Plane :=
  {z | 0 ≤ z 0 ∧ 0 ≤ z 1}

/-- The states with infection present, $\{(I, R) : I > 0,\ R \ge 0\}$. -/
def infectedStates : Set Plane :=
  {z | 0 < z 0 ∧ 0 ≤ z 1}

/-- An equilibrium $e$ of a planar vector field $F$ is asymptotically stable relative to a set
$D$ of initial states: it is an equilibrium; every forward solution starting in $D$ close
enough to $e$ stays within any given distance of $e$; and every forward solution starting in
$D$ close enough to $e$ converges to $e$. A forward solution is an integral curve on
$[0, \infty)$. -/
def IsAsymptoticallyStableOn (F : Plane → Plane) (D : Set Plane) (e : Plane) : Prop :=
  F e = 0 ∧
    (∀ ε > 0, ∃ δ > 0, ∀ γ : ℝ → Plane, IsIntegralCurveOn γ (fun _ => F) (Ici 0) →
      γ 0 ∈ D → dist (γ 0) e < δ → ∀ t, 0 ≤ t → dist (γ t) e < ε) ∧
    ∃ δ > 0, ∀ γ : ℝ → Plane, IsIntegralCurveOn γ (fun _ => F) (Ici 0) →
      γ 0 ∈ D → dist (γ 0) e < δ → Tendsto γ atTop (𝓝 e)

/-- An equilibrium $e$ of a planar vector field $F$ is globally asymptotically stable relative
to a set $D$ of initial states: it is an equilibrium; every forward solution starting in $D$
close enough to $e$ stays within any given distance of $e$; and every forward solution
starting anywhere in $D$ converges to $e$. A forward solution is an integral curve on
$[0, \infty)$. -/
def IsGloballyAsymptoticallyStableOn (F : Plane → Plane) (D : Set Plane) (e : Plane) : Prop :=
  F e = 0 ∧
    (∀ ε > 0, ∃ δ > 0, ∀ γ : ℝ → Plane, IsIntegralCurveOn γ (fun _ => F) (Ici 0) →
      γ 0 ∈ D → dist (γ 0) e < δ → ∀ t, 0 ≤ t → dist (γ t) e < ε) ∧
    ∀ γ : ℝ → Plane, IsIntegralCurveOn γ (fun _ => F) (Ici 0) → γ 0 ∈ D →
      Tendsto γ atTop (𝓝 e)

/-- A saddle-node: an equilibrium $e$ of a planar vector field $F$, twice continuously
differentiable at $e$, whose Jacobian $J$ has determinant $0$ and nonzero trace (one zero
eigenvalue and one nonzero eigenvalue, the trace), with nonzero quadratic coefficient along
the kernel: $w \cdot D^2F(e)(v, v) \ne 0$ whenever $v \ne 0$ spans the kernel of $J$ and
$w \ne 0$ the kernel of $J^{\top}$. Then the flow restricted to a centre manifold is
$\dot x = a x^2 + O(x^3)$ with $a \ne 0$, so $e$ is a saddle-node: two hyperbolic sectors
and one parabolic sector, which is stable when the trace is negative and unstable when it is
positive (Z. Zhang, T. Ding, W. Huang and Z. Dong, *Qualitative Theory of Differential
Equations*, Transl. Math. Monogr. 101, AMS, 1992, Chapter 2, Theorem 7.1). -/
def IsSaddleNode (F : Plane → Plane) (e : Plane) : Prop :=
  F e = 0 ∧ ContDiffAt ℝ 2 F e ∧ (jacobian F e).det = 0 ∧ (jacobian F e).trace ≠ 0 ∧
    ∀ v w : Plane, v ≠ 0 → w ≠ 0 → jacobian F e *ᵥ v = 0 → w ᵥ* jacobian F e = 0 →
      w ⬝ᵥ fderiv ℝ (fderiv ℝ F) e v v ≠ 0

/-- A planar vector field $F$ is orbitally equivalent near $e$, up to order $k$, to the
vector field $N$: a smooth change of coordinates $\Phi$ with $\Phi(0) = e$ and invertible
derivative at $0$, and a smooth positive time rescaling $\tau$, turn $F$ into
$\tau(z)\, D\Phi(z)^{-1} F(\Phi(z)) = N(z) + o(|z|^k)$ as $z \to 0$. -/
def IsOrbitallyEquivalentUpTo (F : Plane → Plane) (e : Plane) (N : Plane → Plane) (k : ℕ) :
    Prop :=
  ∃ (Φ : Plane → Plane) (τ : Plane → ℝ), ContDiffAt ℝ (⊤ : ℕ∞) Φ 0 ∧ Φ 0 = e ∧
    (fderiv ℝ Φ 0).IsInvertible ∧ ContDiffAt ℝ (⊤ : ℕ∞) τ 0 ∧ 0 < τ 0 ∧
    (fun z => τ z • (fderiv ℝ Φ z).inverse (F (Φ z)) - N z) =o[𝓝 0] fun z => ‖z‖ ^ k

/-- A cusp of codimension 2: near $e$, the planar vector field $F$ is orbitally equivalent up
to order 2 to $\dot x = y$, $\dot y = x^2 + c\,xy$ for some $c \ne 0$ (a nilpotent singularity
with nonzero coefficients of $x^2$ and $xy$ in its normal form). Source: Lu, Gao, Huang and Wang,
J. Math. Biol. 86 (2023), proof of Theorem 2.5, (2.15). -/
def IsCuspOfCodimTwo (F : Plane → Plane) (e : Plane) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ IsOrbitallyEquivalentUpTo F e (fun z => ![z 1, z 0 ^ 2 + c * z 0 * z 1]) 2

/-- A cusp of codimension 3: near $e$, the planar vector field $F$ is orbitally equivalent up
to order 4 to $\dot x = y$, $\dot y = x^2 + c\,x^3 y$ for some $c \ne 0$ (the normal form of
Dumortier, Roussarie and Sotomayor). Source: Lu, Gao, Huang and Wang, J. Math. Biol. 86 (2023),
proof of Theorem 2.5, (2.16). -/
def IsCuspOfCodimThree (F : Plane → Plane) (e : Plane) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ IsOrbitallyEquivalentUpTo F e (fun z => ![z 1, z 0 ^ 2 + c * z 0 ^ 3 * z 1]) 4

/-- The map $h$ carries orbit arcs of $F$ in $U$ to orbit arcs of $G$ in $V$, preserving the
direction of time: for every integral curve $\gamma$ of $F$ on an interval $[a, b]$ ($a < b$)
staying in $U$, there are an integral curve $\zeta$ of $G$ on an interval
$[\theta(a), \theta(b)]$ staying in $V$ and a continuous increasing time change $\theta$ with
$h(\gamma(t)) = \zeta(\theta(t))$ for $t \in [a, b]$. -/
def MapsOrbitArcs (F G : Plane → Plane) (U V : Set Plane) (h : Plane → Plane) : Prop :=
  ∀ (γ : ℝ → Plane) (a b : ℝ), a < b → IsIntegralCurveOn γ (fun _ => F) (Icc a b) →
    MapsTo γ (Icc a b) U →
    ∃ (ζ : ℝ → Plane) (θ : ℝ → ℝ), StrictMonoOn θ (Icc a b) ∧ ContinuousOn θ (Icc a b) ∧
      IsIntegralCurveOn ζ (fun _ => G) (Icc (θ a) (θ b)) ∧ MapsTo ζ (Icc (θ a) (θ b)) V ∧
      ∀ t ∈ Icc a b, h (γ t) = ζ (θ t)

/-- Local topological equivalence of families of planar vector fields: the family $F_r$ near
$(r_0, z_0)$ is equivalent to the family $G_s$ near $(s_0, w_0)$ if a homeomorphism $\varphi$
between open neighbourhoods of $r_0$ and $s_0$ with $\varphi(r_0) = s_0$, an open neighbourhood
$U$ of $z_0$, and for each parameter $r$ a homeomorphism $h_r$ from $U$ onto an open set
$h_r(U)$ (with $h_{r_0}(z_0) = w_0$) carry the orbits of $F_r$ in $U$ onto the orbits of
$G_{\varphi(r)}$ in $h_r(U)$, preserving the direction of time. The image neighbourhood $h_r(U)$
moves with the parameter, as in Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory*,
3rd ed., Springer, 2004, Definition 2.8; fixing the domain to one neighbourhood $U$ loses
nothing, as an equivalence restricts to a smaller neighbourhood. -/
def IsLocallyEquivalentFamily {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    (F : P → Plane → Plane) (r₀ : P) (z₀ : Plane) (G : Q → Plane → Plane) (s₀ : Q)
    (w₀ : Plane) : Prop :=
  ∃ φ : OpenPartialHomeomorph P Q, r₀ ∈ φ.source ∧ φ r₀ = s₀ ∧
    ∃ U : Set Plane, IsOpen U ∧ z₀ ∈ U ∧
      ∀ r ∈ φ.source, ∃ h : OpenPartialHomeomorph Plane Plane,
        h.source = U ∧ (r = r₀ → h z₀ = w₀) ∧
        MapsOrbitArcs (F r) (G (φ r)) U h.target h ∧
        MapsOrbitArcs (G (φ r)) (F r) h.target U h.symm

/-- The normal form family of Dumortier, Roussarie and Sotomayor for the cusp of codimension 3,
$$\dot x = y, \qquad \dot y = \mu_1 + \mu_2 y + \mu_3 xy + x^2 + \sigma x^3 y,$$
with parameters $\mu = (\mu_1, \mu_2, \mu_3)$ and sign $\sigma = \pm 1$. Source: F. Dumortier,
R. Roussarie and J. Sotomayor, "Generic 3-parameter families of vector fields on the plane,
unfolding a singularity with nilpotent linear part. The cusp case of codimension 3", Ergodic
Theory Dynam. Systems 7 (1987), 375–413. -/
def cuspNormalFamily (σ : ℝ) (μ : Fin 3 → ℝ) (z : Plane) : Plane :=
  ![z 1, μ 0 + μ 1 * z 1 + μ 2 * z 0 * z 1 + z 0 ^ 2 + σ * z 0 ^ 3 * z 1]

/-- A limit cycle of a planar vector field $F$: the orbit of a nonconstant periodic solution
$\gamma$ that is isolated, in that some neighbourhood of it contains the orbit of no other
nonconstant periodic solution. -/
def IsLimitCycle (F : Plane → Plane) (γ : ℝ → Plane) : Prop :=
  IsIntegralCurve γ (fun _ => F) ∧ (∃ T > 0, Function.Periodic γ T) ∧ (∃ s t, γ s ≠ γ t) ∧
    ∃ N ∈ 𝓝ˢ (range γ), ∀ η : ℝ → Plane, IsIntegralCurve η (fun _ => F) →
      (∃ T > 0, Function.Periodic η T) → (∃ s t, η s ≠ η t) → range η ⊆ N →
        range η = range γ

/-- **Degenerate Bogdanov–Takens bifurcation in the SIRS model with double-exposure
incidence** (Lu, Gao, Huang and Wang). Write $F_{p,A,\mathcal R_0,q}$ for the reduced field
$\dot I = I(1 + pI)(A - I - R) - (A/\mathcal R_0) I$, $\dot R = qI - R$ (`reducedField`),
$J$ for Jacobians, $\mathcal R_0^* = 4Ap(1+q)/(1+q+Ap)^2$, $A^* = (q+1)\sqrt{4p+q}/(p\sqrt q)$
and $p^* = (q^3 + 2q^2)/4$. Stability is relative to a set of initial states: the closed first
quadrant for $E_0 = (0, 0)$ and $\{I > 0, R \ge 0\}$ for an endemic equilibrium.

1. *(Reduction.)* Let $b, d, \beta, \alpha, \gamma_R > 0$ and $\nu \ge 0$. Along every forward
   solution of the SIRS system, $N = S + I + R$ satisfies
   $N(t) = b/d + (N(0) - b/d) e^{-dt}$, so the plane $N = b/d$ is invariant and attracting. A
   solution on that plane, after $I \mapsto \beta I/(d+\gamma_R)$,
   $R \mapsto \beta R/(d+\gamma_R)$ and $t \mapsto (d+\gamma_R) t$, solves the reduced system
   with $p = \nu(d+\gamma_R)/\beta$, $A = b\beta/(d(d+\gamma_R))$,
   $\mathcal R_0 = b\beta/(d(d+\alpha))$ and $q = \alpha/(d+\gamma_R)$; these satisfy
   $q\mathcal R_0 < A < (q+1)\mathcal R_0$.
2. *(Equilibria.)* Let $p \ge 0$ and $A, \mathcal R_0, q > 0$. A point with $I, R > 0$ is an
   equilibrium if and only if $R = qI$, $I < A$ and
   $p(q+1)I^2 + (1 + q - Ap)I + A/\mathcal R_0 - A = 0$; and $\mathcal R_0^* \le 1$. If also
   $q\mathcal R_0 < A < (q+1)\mathcal R_0$:
   - if $\mathcal R_0 \le 1$ and $p \le (1+q)/A$, or $\mathcal R_0 < \mathcal R_0^*$ and
     $p > (1+q)/A$, then $E_0$ is the only equilibrium in the closed first quadrant and is
     globally asymptotically stable;
   - if $\mathcal R_0 > 1$ and $p \le 1/A$, there is exactly one equilibrium with $I, R > 0$,
     and it is globally asymptotically stable;
   - if $\mathcal R_0^* < \mathcal R_0 < 1$ and $p > (1+q)/A$, then $E_0$ is asymptotically
     stable and there are exactly two equilibria with $I, R > 0$: a hyperbolic saddle $E_-$
     ($\det J < 0$) and an anti-saddle $E_+$ ($\det J > 0$).
3. *(Cusp.)* Let $A, q > 0$, $p > (1+q)/A$, $\mathcal R_0 = \mathcal R_0^*$ and
   $q\mathcal R_0 < A < (q+1)\mathcal R_0$. There is exactly one equilibrium $E^*$ with
   $I, R > 0$; it is a saddle-node with a stable parabolic sector ($\operatorname{tr} J < 0$) if
   $A < A^*$ and with an unstable one ($\operatorname{tr} J > 0$) if $A > A^*$; if $A = A^*$, it
   is a cusp of codimension 2 when $p \ne p^*$ and a cusp of codimension 3 when $p = p^*$.
4. *(Unfolding.)* Let $q > 0$, take $p^*$, $A^* = A^*(p^*, q)$ and
   $\mathcal R_0^* = \mathcal R_0^*(p^*, A^*, q)$, and let
   $E^* = (I^*, qI^*)$ with $I^* = (A^*p^* - q - 1)/(2p^*(q+1))$. Then $E^*$ is a cusp of
   codimension 3 of $F_{p^*, A^*, \mathcal R_0^*, q}$; the family $F_{p, A, \mathcal R_0, q}$
   with parameters $(\mathcal R_0, A, p)$ near $(\mathcal R_0^*, A^*, p^*)$ is locally
   topologically equivalent near $E^*$ to the normal form family
   $\dot x = y$, $\dot y = \mu_1 + \mu_2 y + \mu_3 xy + x^2 \pm x^3 y$ near $\mu = 0$ and the
   origin (a full unfolding of the degenerate Bogdanov–Takens singularity of codimension 3);
   and arbitrarily close to $(\mathcal R_0^*, A^*, p^*)$ there are parameters at which the
   reduced system has two distinct limit cycles arbitrarily close to $E^*$. This item concerns
   the planar system for every $q > 0$; the point $(\mathcal R_0^*, A^*, p^*)$ also satisfies
   $q\mathcal R_0 < A < (q+1)\mathcal R_0$, and so comes from SIRS parameters, only for $q$
   between $2$ and the real root ($\approx 2.5115$) of $q^3 - q^2 - 3q - 2$.

Through the equivalence, the bifurcation set of the reduced system near
$(\mathcal R_0^*, A^*, p^*)$ is that of the normal form family, which Dumortier, Roussarie and
Sotomayor describe: saddle-node, Hopf, homoclinic and double-limit-cycle bifurcations in
codimension 1, and Bogdanov–Takens, degenerate Hopf, degenerate homoclinic and simultaneous
Hopf and homoclinic bifurcations in codimension 2; along it, two limit cycles appear in a Hopf
bifurcation of codimension 2 and disappear in a homoclinic bifurcation of codimension 2.

Source: M. Lu, D. Gao, J. Huang and H. Wang, "Relative prevalence-based dispersal in an
epidemic patch model", Journal of Mathematical Biology 86 (2023), article 52,
https://doi.org/10.1007/s00285-023-01887-8: Lemma 2.1 (item 1); (2.5), (2.7), Table 1 and
Remark 2.3 (item 2); Theorem 2.5 (item 3); Theorem 2.7 (item 4). The double-exposure incidence
is from P. van den Driessche and J. Watmough, "A simple SIS epidemic model with a backward
bifurcation", Journal of Mathematical Biology 40 (2000), 525–540,
https://doi.org/10.1007/s002850000032. -/
theorem_wanted degenerate_bogdanovTakens_double_exposure_sirs :
    (∀ b d β ν α γR : ℝ, 0 < b → 0 < d → 0 < β → 0 ≤ ν → 0 < α → 0 < γR →
      (∀ x : ℝ → Fin 3 → ℝ, IsIntegralCurveOn x (fun _ => sirsField b d β ν α γR) (Ici 0) →
        ∀ t, 0 ≤ t → x t 0 + x t 1 + x t 2 =
          b / d + (x 0 0 + x 0 1 + x 0 2 - b / d) * Real.exp (-(d * t))) ∧
      (∀ x : ℝ → Fin 3 → ℝ, IsIntegralCurveOn x (fun _ => sirsField b d β ν α γR) (Ici 0) →
        x 0 0 + x 0 1 + x 0 2 = b / d →
        IsIntegralCurveOn
          (fun s => ![β * x (s / (d + γR)) 1 / (d + γR), β * x (s / (d + γR)) 2 / (d + γR)])
          (fun _ => reducedField (ν * (d + γR) / β) (b * β / (d * (d + γR)))
            (b * β / (d * (d + α))) (α / (d + γR))) (Ici 0)) ∧
      α / (d + γR) * (b * β / (d * (d + α))) < b * β / (d * (d + γR)) ∧
      b * β / (d * (d + γR)) < (α / (d + γR) + 1) * (b * β / (d * (d + α)))) ∧
    (∀ p A R₀ q : ℝ, 0 ≤ p → 0 < A → 0 < R₀ → 0 < q →
      (∀ z : Plane, 0 < z 0 → 0 < z 1 →
        (reducedField p A R₀ q z = 0 ↔
          z 1 = q * z 0 ∧ z 0 < A ∧
            p * (q + 1) * z 0 ^ 2 + (1 + q - A * p) * z 0 + A / R₀ - A = 0)) ∧
      criticalR0 p A q ≤ 1 ∧
      (q * R₀ < A → A < (q + 1) * R₀ →
        (((R₀ ≤ 1 ∧ p ≤ (1 + q) / A) ∨ (R₀ < criticalR0 p A q ∧ (1 + q) / A < p)) →
          (∀ z ∈ closedQuadrant, reducedField p A R₀ q z = 0 → z = 0) ∧
          IsGloballyAsymptoticallyStableOn (reducedField p A R₀ q) closedQuadrant 0) ∧
        (1 < R₀ → p ≤ 1 / A →
          ∃ e : Plane, (0 < e 0 ∧ 0 < e 1 ∧ reducedField p A R₀ q e = 0) ∧
            (∀ e' : Plane, 0 < e' 0 → 0 < e' 1 → reducedField p A R₀ q e' = 0 → e' = e) ∧
            IsGloballyAsymptoticallyStableOn (reducedField p A R₀ q) infectedStates e) ∧
        (criticalR0 p A q < R₀ → R₀ < 1 → (1 + q) / A < p →
          IsAsymptoticallyStableOn (reducedField p A R₀ q) closedQuadrant 0 ∧
          ∃ eₘ eₚ : Plane, eₘ ≠ eₚ ∧
            (0 < eₘ 0 ∧ 0 < eₘ 1 ∧ reducedField p A R₀ q eₘ = 0) ∧
            (0 < eₚ 0 ∧ 0 < eₚ 1 ∧ reducedField p A R₀ q eₚ = 0) ∧
            (∀ e' : Plane, 0 < e' 0 → 0 < e' 1 → reducedField p A R₀ q e' = 0 →
              e' = eₘ ∨ e' = eₚ) ∧
            (jacobian (reducedField p A R₀ q) eₘ).det < 0 ∧
            0 < (jacobian (reducedField p A R₀ q) eₚ).det))) ∧
    (∀ p A q : ℝ, 0 < A → 0 < q → (1 + q) / A < p →
      q * criticalR0 p A q < A → A < (q + 1) * criticalR0 p A q →
      ∃ e : Plane, (0 < e 0 ∧ 0 < e 1 ∧ reducedField p A (criticalR0 p A q) q e = 0) ∧
        (∀ e' : Plane, 0 < e' 0 → 0 < e' 1 → reducedField p A (criticalR0 p A q) q e' = 0 →
          e' = e) ∧
        (A < criticalA p q → IsSaddleNode (reducedField p A (criticalR0 p A q) q) e ∧
          (jacobian (reducedField p A (criticalR0 p A q) q) e).trace < 0) ∧
        (criticalA p q < A → IsSaddleNode (reducedField p A (criticalR0 p A q) q) e ∧
          0 < (jacobian (reducedField p A (criticalR0 p A q) q) e).trace) ∧
        (A = criticalA p q → p ≠ criticalP q →
          IsCuspOfCodimTwo (reducedField p A (criticalR0 p A q) q) e) ∧
        (A = criticalA p q → p = criticalP q →
          IsCuspOfCodimThree (reducedField p A (criticalR0 p A q) q) e)) ∧
    (∀ q : ℝ, 0 < q →
      let p₀ := criticalP q
      let A₀ := criticalA p₀ q
      let r₀ : Fin 3 → ℝ := ![criticalR0 p₀ A₀ q, A₀, p₀]
      let I₀ := (A₀ * p₀ - q - 1) / (2 * p₀ * (q + 1))
      let e₀ : Plane := ![I₀, q * I₀]
      let F : (Fin 3 → ℝ) → Plane → Plane := fun r => reducedField (r 2) (r 1) (r 0) q
      IsCuspOfCodimThree (F r₀) e₀ ∧
        (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ IsLocallyEquivalentFamily F r₀ e₀ (cuspNormalFamily σ) 0 0) ∧
        ∀ W ∈ 𝓝 r₀, ∀ U ∈ 𝓝 e₀, ∃ r ∈ W, ∃ γ₁ γ₂ : ℝ → Plane,
          IsLimitCycle (F r) γ₁ ∧ IsLimitCycle (F r) γ₂ ∧ range γ₁ ≠ range γ₂ ∧
            range γ₁ ⊆ U ∧ range γ₂ ⊆ U)

end WantedExt.Biology.Epidemiology.DoubleExposureSIRSWanted
