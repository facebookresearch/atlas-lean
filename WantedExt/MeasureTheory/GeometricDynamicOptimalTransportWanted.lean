/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.MeasureTheory.OptimalTransport.MongeKantorovich
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Operations
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Geometric and dynamic optimal transport

Definitions of geometric and dynamic optimal transport, each stated with the properties its page
records: the $c$-transform and $c$-concave potentials, Monge's problem and its Kantorovich
relaxation, distributional solutions of the continuity equation, McCann's displacement
interpolation, and the Benamou–Brenier kinetic action functional.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff BoundedContinuousFunction ZeroAtInfty

open MathlibExt.Analysis.OptimalTransportWanted.Analysis (Couplings kantorovichCost)

@[expose] public noncomputable section

namespace WantedExt.MeasureTheory.GeometricDynamicOptimalTransportWanted

-- Euclidean space `ℝᵈ`.
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- **$c$-transform and $c$-concave potentials.** Let $X$ and $Y$ be nonempty sets and
$c : X \times Y \to \mathbb{R}$ a cost. The data are the $c$-transform
$\psi \mapsto \psi^c$ with $\psi^c(x) = \inf_{y \in Y} (c(x, y) - \psi(y))$, the
$\bar{c}$-transform $\varphi \mapsto \varphi^{\bar c}$ with
$\varphi^{\bar c}(y) = \inf_{x \in X} (c(x, y) - \varphi(x))$, the predicate "$\varphi$ is
$c$-concave", and the $c$-superdifferential $\partial^c \varphi$, with the following properties.

1. The two transform formulas hold, with values in $[-\infty, \infty]$ and the convention
   $c(x, y) - (-\infty) = +\infty$ (the page applies them to potentials with values in
   $[-\infty, \infty)$ that are not identically $-\infty$; the formulas are used here for every
   potential).
2. A potential $\varphi : X \to [-\infty, \infty)$ is $c$-concave if and only if it is not
   identically $-\infty$ and $\varphi = \psi^c$ for some $\psi : Y \to [-\infty, \infty)$ not
   identically $-\infty$; equivalently, $\varphi$ is not identically $-\infty$ and
   $\varphi = (\varphi^{\bar c})^c$.
3. For a $c$-concave $\varphi$,
   $\partial^c \varphi = \{(x, y) : \varphi(x) + \varphi^{\bar c}(y) = c(x, y)\}$.
4. When $X$ and $Y$ are identified with $\mathbb{R}^d$ (through bijections) and
   $c(x, y) = \frac12 |x - y|^2$,
   $\varphi$ is $c$-concave if and only if $u(x) = \frac12 |x|^2 - \varphi(x)$ is proper (never
   $-\infty$ and not identically $+\infty$), convex (its epigraph is convex) and lower
   semicontinuous; and then $(x, y) \in \partial^c \varphi$ if and only if $y \in \partial u(x)$,
   that is, $u(x) < \infty$ and $u(z) \ge u(x) + \langle y, z - x \rangle$ for every $z$.

Potentials take values in `EReal`; "values in $[-\infty, \infty)$" is `≠ ⊤` at every point.

Source: C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen
Wissenschaften 338, Springer, 2009, Chapter 5, Definition 5.2 and Proposition 5.8
(https://doi.org/10.1007/978-3-540-71050-9).

Source: F. Santambrogio, *Optimal Transport for Applied Mathematicians*, Birkhäuser, 2015,
Section 1.6.1 (https://doi.org/10.1007/978-3-319-20828-2). -/
public def_wanted cTransformData {X Y : Type*} [Nonempty X] [Nonempty Y] (c : X × Y → ℝ) :
    { D : ((Y → EReal) → X → EReal) × ((X → EReal) → Y → EReal) × ((X → EReal) → Prop) ×
        ((X → EReal) → Set (X × Y)) //
      (∀ ψ x, D.1 ψ x = ⨅ y, ((c (x, y) : ℝ) : EReal) - ψ y) ∧
      (∀ φ y, D.2.1 φ y = ⨅ x, ((c (x, y) : ℝ) : EReal) - φ x) ∧
      (∀ φ : X → EReal, (∀ x, φ x ≠ ⊤) →
        (D.2.2.1 φ ↔ (∃ x, φ x ≠ ⊥) ∧ ∃ ψ : Y → EReal, (∀ y, ψ y ≠ ⊤) ∧ (∃ y, ψ y ≠ ⊥) ∧
          φ = D.1 ψ) ∧
        (D.2.2.1 φ ↔ (∃ x, φ x ≠ ⊥) ∧ φ = D.1 (D.2.1 φ))) ∧
      (∀ φ : X → EReal, D.2.2.1 φ →
        D.2.2.2 φ = {p | φ p.1 + D.2.1 φ p.2 = ((c p : ℝ) : EReal)}) ∧
      (∀ (d : ℕ) (eX : X ≃ Euc d) (eY : Y ≃ Euc d),
        (∀ x y, c (x, y) = ‖eX x - eY y‖ ^ 2 / 2) →
        ∀ φ : X → EReal, (∀ x, φ x ≠ ⊤) →
          let u : Euc d → EReal := fun z => ((‖z‖ ^ 2 / 2 : ℝ) : EReal) - φ (eX.symm z)
          (D.2.2.1 φ ↔ ((∀ z, u z ≠ ⊥) ∧ (∃ z, u z ≠ ⊤) ∧
              Convex ℝ {p : Euc d × ℝ | u p.1 ≤ (p.2 : EReal)} ∧ LowerSemicontinuous u)) ∧
          (D.2.2.1 φ → ∀ x y, (x, y) ∈ D.2.2.2 φ ↔
            (u (eX x) ≠ ⊤ ∧ ∀ z, u (eX x) + ((inner ℝ (eY y) (z - eX x) : ℝ) : EReal) ≤ u z))) }

/-- **Monge's optimal transport problem and Kantorovich relaxation.** Let $\mu$ and $\nu$ be
probability measures on measurable spaces $X$ and $Y$ and let $c : X \times Y \to [0, \infty]$ be
measurable. A transport map from $\mu$ to $\nu$ is a measurable $T : X \to Y$ with
$T_\# \mu = \nu$. The value of Monge's problem is
$M = \inf \{\int_X c(x, T(x))\, d\mu(x) : T \text{ a transport map from } \mu \text{ to } \nu\}$
(the infimum of the empty set being $+\infty$), and:

* every transport map $T$ gives the coupling $\pi_T = (\mathrm{id}_X, T)_\# \mu$ of $\mu$ and
  $\nu$, whose Kantorovich cost $\int c\, d\pi_T$ is $\int_X c(x, T(x))\, d\mu(x)$;
* hence the Kantorovich infimum $\inf_\pi \int c\, d\pi$ over the couplings is at most $M$;
* the set of transport maps can be empty: for some probability measures $\mu'$ and $\nu'$ on some
  measurable spaces there is no transport map;
* Monge's infimum need not be attained when transport maps exist: for some probability measures
  and measurable cost there are transport maps, but none attains the infimum.

Couplings and the Kantorovich cost are `Couplings` and `kantorovichCost`.

Source: C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen
Wissenschaften 338, Springer, 2009, Introduction and Chapter 1, pp. 3–10
(https://doi.org/10.1007/978-3-540-71050-9).

Source: F. Santambrogio, *Optimal Transport for Applied Mathematicians*, Birkhäuser, 2015,
Section 1.1 (https://doi.org/10.1007/978-3-319-20828-2). -/
public def_wanted mongeProblem {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : X × Y → ℝ≥0∞) (_hc : Measurable c) :
    { M : ℝ≥0∞ //
      M = (⨅ (T : X → Y) (_ : Measurable T ∧ μ.map T = ν), ∫⁻ x, c (x, T x) ∂μ) ∧
      (∀ T : X → Y, Measurable T → μ.map T = ν →
        μ.map (fun x => (x, T x)) ∈ Couplings μ ν ∧
          kantorovichCost c (μ.map (fun x => (x, T x))) = ∫⁻ x, c (x, T x) ∂μ) ∧
      (⨅ π ∈ Couplings μ ν, kantorovichCost c π) ≤ M ∧
      (∃ (X' Y' : Type) (_ : MeasurableSpace X') (_ : MeasurableSpace Y')
          (μ' : Measure X') (ν' : Measure Y'),
        IsProbabilityMeasure μ' ∧ IsProbabilityMeasure ν' ∧
          ¬ ∃ T : X' → Y', Measurable T ∧ μ'.map T = ν') ∧
      (∃ (X' Y' : Type) (_ : MeasurableSpace X') (_ : MeasurableSpace Y')
          (μ' : Measure X') (ν' : Measure Y') (c' : X' × Y' → ℝ≥0∞),
        IsProbabilityMeasure μ' ∧ IsProbabilityMeasure ν' ∧ Measurable c' ∧
          (∃ T : X' → Y', Measurable T ∧ μ'.map T = ν') ∧
          ¬ ∃ T : X' → Y', Measurable T ∧ μ'.map T = ν' ∧
            ∫⁻ x, c' (x, T x) ∂μ' =
              ⨅ (S : X' → Y') (_ : Measurable S ∧ μ'.map S = ν'), ∫⁻ x, c' (x, S x) ∂μ') }

/-- **Distributional solutions of the continuity equation.** Let $d \ge 1$, let
$(\rho_t)_{t \in [0, 1]}$ be a narrowly continuous curve of Borel probability measures on
$\mathbb{R}^d$, and let $v : (0, 1) \times \mathbb{R}^d \to \mathbb{R}^d$ be a Borel vector field
with $\int_0^1 \int |v_t(x)|\, d\rho_t(x)\, dt < \infty$. The proposition "$(\rho_t, v_t)$ is a
distributional solution of $\partial_t \rho_t + \nabla \cdot (\rho_t v_t) = 0$ on
$(0, 1) \times \mathbb{R}^d$" holds if and only if
$\int_0^1 \int (\partial_t \varphi(t, x) + \nabla_x \varphi(t, x) \cdot v_t(x))\, d\rho_t(x)\, dt
= 0$ for every smooth compactly supported $\varphi$ with support in $(0, 1) \times \mathbb{R}^d$;
equivalently, if and only if for every smooth compactly supported $\psi$ on $\mathbb{R}^d$ the map
$t \mapsto \int \psi\, d\rho_t$ is absolutely continuous on $[0, 1]$ with derivative
$\int \nabla \psi \cdot v_t\, d\rho_t$ at almost every $t \in (0, 1)$.

The curve is a map `ℝ → ProbabilityMeasure (Euc d)` (whose topology is narrow convergence),
continuous on $[0, 1]$; only its values on $[0, 1]$ and the values of `v` on $(0, 1)$ enter.
Derivatives are Fréchet derivatives: $\partial_t \varphi + \nabla_x \varphi \cdot v$ is
$D\varphi(t, x)(1, v_t(x))$ and $\nabla \psi \cdot v$ is $D\psi(x)(v)$. Integrals are Lebesgue
integrals, taken to be $0$ when the integrand is not integrable.

Source: L. Ambrosio, N. Gigli and G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
Probability Measures*, 2nd ed., Birkhäuser, 2008, Chapter 8, Section 8.1
(https://doi.org/10.1007/978-3-7643-8722-8).

Source: F. Santambrogio, *Optimal Transport for Applied Mathematicians*, Birkhäuser, 2015,
Section 4.1.2 (https://doi.org/10.1007/978-3-319-20828-2). -/
public def_wanted IsContinuityEquationSolution (d : ℕ) (_hd : 1 ≤ d)
    (ρ : ℝ → ProbabilityMeasure (Euc d)) (_hρ : ContinuousOn ρ (Icc 0 1))
    (v : ℝ → Euc d → Euc d) (_hv : Measurable fun p : Ioo (0 : ℝ) 1 × Euc d => v p.1 p.2)
    (_hint : ∫⁻ t in Ioo 0 1, ∫⁻ x, ‖v t x‖ₑ ∂(ρ t : Measure (Euc d)) < ⊤) :
    { P : Prop //
      (P ↔ ∀ φ : ℝ × Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo 0 1 ×ˢ univ →
        ∫ t in Ioo 0 1, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(ρ t : Measure (Euc d)) = 0) ∧
      (P ↔ ∀ ψ : Euc d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        AbsolutelyContinuousOnInterval (fun t => ∫ x, ψ x ∂(ρ t : Measure (Euc d))) 0 1 ∧
        ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
          HasDerivAt (fun s => ∫ x, ψ x ∂(ρ s : Measure (Euc d)))
            (∫ x, fderiv ℝ ψ x (v t x) ∂(ρ t : Measure (Euc d))) t) }

-- The quadratic transport cost `∫ |x - y|² dπ(x, y)`.
def quadraticCost {d : ℕ} (π : Measure (Euc d × Euc d)) : ℝ≥0∞ :=
  ∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π

/-- **McCann's displacement interpolation.** Let $d \ge 1$, let $\mu_0, \mu_1$ be Borel
probability measures on $\mathbb{R}^d$ with finite second moments, and let $\pi$ be a coupling of
$\mu_0$ and $\mu_1$ minimizing $\int |x - y|^2\, d\pi$ among couplings. The displacement
interpolation associated with $\pi$ is the curve $\mu_t = (e_t)_\# \pi$, $t \in [0, 1]$, with
$e_t(x, y) = (1 - t) x + t y$, and:

* each $\mu_t$ is a probability measure with finite second moment;
* if $\mu_0$ is absolutely continuous with respect to Lebesgue measure, there are a convex set
  $C$ of full $\mu_0$-measure and a convex $\psi : C \to \mathbb{R}$ such that every optimal
  coupling equals $(\mathrm{id}, \nabla\psi)_\# \mu_0$ (Brenier's theorem), and
  $\mu_t = ((1 - t)\,\mathrm{id} + t \nabla\psi)_\# \mu_0$ for every $t \in [0, 1]$;
* if $\mu_0$ is absolutely continuous, so is $\mu_t$ for every $t \in [0, 1)$, and for $t = 1$
  when $\mu_1$ is absolutely continuous.

The curve is a map `ℝ → Measure (Euc d)`; only its values on $[0, 1]$ are specified.
The potential is a function on $\mathbb{R}^d$ that is convex on $C$ (the page's potential may be
$+\infty$ off a convex set, and only its values near $\mu_0$-almost every point enter);
$\nabla\psi$ is `gradient ψ` (zero where `ψ` is not differentiable). Couplings are `Couplings`.

Source: R. J. McCann, *A convexity principle for interacting gases*, Adv. Math. 128(1) (1997),
153–179, Section 1 (https://doi.org/10.1006/aima.1997.1634).

Source: C. Villani, *Topics in Optimal Transportation*, AMS, 2003, Chapter 5, Section 5.1
(https://doi.org/10.1090/gsm/058). -/
public def_wanted displacementInterpolation (d : ℕ) (_hd : 1 ≤ d)
    (μ₀ μ₁ : Measure (Euc d)) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (_h₀ : ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ₀ < ⊤) (_h₁ : ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ₁ < ⊤)
    (π : Measure (Euc d × Euc d)) (_hπ : π ∈ Couplings μ₀ μ₁)
    (_hopt : ∀ π' ∈ Couplings μ₀ μ₁, quadraticCost π ≤ quadraticCost π') :
    { μt : ℝ → Measure (Euc d) //
      (∀ t ∈ Icc (0 : ℝ) 1, μt t = π.map fun p => (1 - t) • p.1 + t • p.2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsProbabilityMeasure (μt t) ∧ ∫⁻ x, ‖x‖ₑ ^ 2 ∂(μt t) < ⊤) ∧
      (μ₀ ≪ volume → ∃ (C : Set (Euc d)) (ψ : Euc d → ℝ), Convex ℝ C ∧ μ₀ Cᶜ = 0 ∧
        ConvexOn ℝ C ψ ∧
        (∀ π' ∈ Couplings μ₀ μ₁, (∀ π'' ∈ Couplings μ₀ μ₁, quadraticCost π' ≤ quadraticCost π'') →
          π' = μ₀.map fun x => (x, gradient ψ x)) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, μt t = μ₀.map fun x => (1 - t) • x + t • gradient ψ x) ∧
      (μ₀ ≪ volume → ∀ t ∈ Ico (0 : ℝ) 1, μt t ≪ volume) ∧
      (μ₀ ≪ volume → μ₁ ≪ volume → μt 1 ≪ volume) }

-- The space-time domain `Q = [0, 1] × Ω`.
abbrev SpaceTime {d : ℕ} (Ω : Set (Euc d)) := {p : ℝ × Euc d // p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Ω}

-- The integral `∫ f dσ` of a real function against a finite signed measure, through its Jordan
-- decomposition.
def signedIntegral {α : Type*} [MeasurableSpace α] (σ : SignedMeasure α) (f : α → ℝ) : ℝ :=
  (∫ a, f a ∂σ.toJordanDecomposition.posPart) - ∫ a, f a ∂σ.toJordanDecomposition.negPart

-- The constraint set `K = {(a, b) ∈ ℝ × ℝᵈ : a + |b|² / 4 ≤ 0}`.
def parabolicSet (d : ℕ) : Set (ℝ × Euc d) := {p | p.1 + ‖p.2‖ ^ 2 / 4 ≤ 0}

-- The pairing `∫_Q a dρ + ∫_Q b · dm`, for a vector measure `m` given by its coordinate signed
-- measures.
def actionPairing {d : ℕ} {Ω : Set (Euc d)} (ρ : SignedMeasure (SpaceTime Ω))
    (m : Fin d → SignedMeasure (SpaceTime Ω)) (a : SpaceTime Ω →ᵇ ℝ)
    (b : SpaceTime Ω →ᵇ Euc d) : ℝ :=
  signedIntegral ρ a + ∑ i, signedIntegral (m i) fun q => b q i

open Classical in
/-- **Benamou–Brenier kinetic action functional.** Let $\Omega \subseteq \mathbb{R}^d$ be a
nonempty closed convex set, $Q = [0, 1] \times \Omega$, and
$K = \{(a, b) : a + \frac14 |b|^2 \le 0\}$. The functional assigns to a finite signed measure
$\rho$ and a finite $\mathbb{R}^d$-valued measure $m$ on $Q$ (given by its coordinates) the value
$\mathcal{B}(\rho, m) = \sup \{\int_Q a\, d\rho + \int_Q b \cdot dm\}$ in $[0, \infty]$, the
supremum running over the bounded continuous $(a, b) : Q \to \mathbb{R} \times \mathbb{R}^d$ with
values in $K$, and:

* the support function of $K$ is $\Phi(r, w) = \sup_{(a, b) \in K} (a r + b \cdot w)$, equal to
  $|w|^2 / r$ for $r > 0$, to $0$ at $(0, 0)$, and to $+\infty$ otherwise;
* $\mathcal{B}$ is jointly convex and positively $1$-homogeneous;
* $\mathcal{B}$ is weakly-$*$ lower semicontinuous: if $(\rho_i, m_i)$ converges to $(\rho, m)$
  along a filter, tested against every continuous function on $Q$ vanishing at infinity, then
  $\mathcal{B}(\rho, m) \le \liminf_i \mathcal{B}(\rho_i, m_i)$;
* if $\mathcal{B}(\rho, m) < \infty$, then $\rho$ is a (nonnegative) finite measure, $m \ll \rho$
  with a density $v = dm / d\rho$, and $\mathcal{B}(\rho, m) = \int_Q |v|^2\, d\rho$; in
  particular, when $\rho$ is $dt \otimes \rho_t$ for an s-finite kernel $t \mapsto \rho_t$ from
  $[0, 1]$ to $\Omega$, $\mathcal{B}(\rho, m) = \int_0^1 \int_\Omega |v(t, x)|^2\, d\rho_t(x)\, dt$.

Finite Radon measures on $Q$ are finite signed measures (`SignedMeasure`), integrated through
their Jordan decompositions; the weak-$*$ topology is that of testing against $C_0(Q)$, which is
the dual pairing of $\mathcal{M}(Q)$ with $C_0(Q)$.

Source: J.-D. Benamou and Y. Brenier, *A computational fluid mechanics solution to the
Monge–Kantorovich mass transfer problem*, Numer. Math. 84(3) (2000), 375–393, Section 2
(https://doi.org/10.1007/s002110050002).

Source: F. Santambrogio, *Optimal Transport for Applied Mathematicians*, Birkhäuser, 2015,
Section 5.3.1, Proposition 5.18 (https://doi.org/10.1007/978-3-319-20828-2). -/
public def_wanted benamouBrenierAction (d : ℕ) (Ω : Set (Euc d)) (_hne : Ω.Nonempty)
    (_hclosed : IsClosed Ω) (_hconv : Convex ℝ Ω) :
    { B : SignedMeasure (SpaceTime Ω) → (Fin d → SignedMeasure (SpaceTime Ω)) → ℝ≥0∞ //
      (∀ ρ m, B ρ m = ⨆ (a : SpaceTime Ω →ᵇ ℝ) (b : SpaceTime Ω →ᵇ Euc d)
        (_ : ∀ q, (a q, b q) ∈ parabolicSet d), ENNReal.ofReal (actionPairing ρ m a b)) ∧
      (∀ (r : ℝ) (w : Euc d),
        (⨆ p ∈ parabolicSet d, ((p.1 * r + inner ℝ p.2 w : ℝ) : EReal)) =
          if 0 < r then ((‖w‖ ^ 2 / r : ℝ) : EReal) else if r = 0 ∧ w = 0 then 0 else ⊤) ∧
      (∀ ρ₁ ρ₂ m₁ m₂ (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        B (t • ρ₁ + (1 - t) • ρ₂) (t • m₁ + (1 - t) • m₂) ≤
          ENNReal.ofReal t * B ρ₁ m₁ + ENNReal.ofReal (1 - t) * B ρ₂ m₂) ∧
      (∀ ρ m (s : ℝ), 0 < s → B (s • ρ) (s • m) = ENNReal.ofReal s * B ρ m) ∧
      (∀ (ι : Type) (F : Filter ι) [F.NeBot] (ρs : ι → SignedMeasure (SpaceTime Ω))
          (ms : ι → Fin d → SignedMeasure (SpaceTime Ω)) ρ m,
        (∀ f : C₀(SpaceTime Ω, ℝ),
          Tendsto (fun i => signedIntegral (ρs i) f) F (𝓝 (signedIntegral ρ f)) ∧
            ∀ j, Tendsto (fun i => signedIntegral (ms i j) f) F (𝓝 (signedIntegral (m j) f))) →
        B ρ m ≤ liminf (fun i => B (ρs i) (ms i)) F) ∧
      (∀ ρ m, B ρ m < ⊤ →
        ∃ (μρ : Measure (SpaceTime Ω)) (_ : IsFiniteMeasure μρ) (v : SpaceTime Ω → Euc d),
          ρ = μρ.toSignedMeasure ∧ (∀ j, Integrable (fun q => v q j) μρ) ∧
          (∀ j, m j = μρ.withDensityᵥ fun q => v q j) ∧
          B ρ m = ∫⁻ q, ‖v q‖ₑ ^ 2 ∂μρ ∧
          ∀ κ : ProbabilityTheory.Kernel ℝ (Euc d), ProbabilityTheory.IsSFiniteKernel κ →
            (∀ t, κ t Ωᶜ = 0) →
            μρ.map Subtype.val = (volume.restrict (Icc (0 : ℝ) 1)).compProd κ →
            B ρ m = ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ x,
              (if h : t ∈ Icc (0 : ℝ) 1 ∧ x ∈ Ω then ‖v ⟨(t, x), h⟩‖ₑ ^ 2 else 0) ∂κ t) }

end WantedExt.MeasureTheory.GeometricDynamicOptimalTransportWanted
