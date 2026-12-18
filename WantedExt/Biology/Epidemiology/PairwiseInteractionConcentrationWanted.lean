/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Independence.Basic

/-!
# Lyapunov concentration of stationary pairwise interaction network models

In a pairwise interaction network (PIN) model, agents on a directed graph carry states in a finite
set; at each step either one uniformly chosen agent mutates, or one uniformly chosen link is
activated and its tail agent updates its state given the state of its head agent. Como, Fagnani
and Zampieri showed that, on asymptotically totally mixing graph sequences, the stationary
distributions of such a model concentrate where the derivative of a mean-field Lyapunov function
along the limit drift vanishes, and that Erdős–Rényi graphs with diverging mean degree are
asymptotically totally mixing almost surely.

Source: G. Como, F. Fagnani and S. Zampieri, "An Invariance Principle-Based Concentration Result
for Large-Scale Stochastic Pairwise Interaction Network Systems", IEEE Transactions on Automatic
Control 71 (2026), 5064–5079, https://doi.org/10.1109/tac.2026.3670758; numbering as in
arXiv:2410.22820v1.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.PairwiseInteractionConcentrationWanted

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology

universe u

variable {A : Type*} [Fintype A] [DecidableEq A] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probability simplex $\mathcal{P}(\mathcal{A})$ of a finite set $\mathcal{A}$: the vectors
$\theta \in \mathbb{R}^{\mathcal{A}}$ with $\theta_a \ge 0$ for every $a$ and
$\sum_{a} \theta_a = 1$, written as the weight vectors of the points of Mathlib's standard
simplex `Convexity.StdSimplex ℝ A` (`Convexity.StdSimplex.range_toFun_comp_weights` gives the
description by coordinates). For an infinite $\mathcal{A}$ it is the set of finitely supported
probability vectors. -/
def simplex (A : Type*) : Set (A → ℝ) :=
  Set.range fun t : Convexity.StdSimplex ℝ A => (t.weights : A → ℝ)

omit [Fintype ι] [DecidableEq ι] in
/-- An interaction network on a finite agent set $\mathcal{V}$ is a directed graph
$\mathcal{G} = (\mathcal{V}, \mathcal{E})$ given by its set of links $\mathcal{E}$: ordered pairs
$(u, v)$ with $u \ne v$ (no self-loops), and at least one link. Source: Como, Fagnani and Zampieri,
IEEE Trans. Automat. Control 71 (2026), Section II. -/
def IsInteractionNetwork (E : Finset (ι × ι)) : Prop :=
  E.Nonempty ∧ ∀ e ∈ E, e.1 ≠ e.2

/-- The complete interaction network on a finite agent set $\mathcal{V}$: all ordered pairs
$(u, v)$ of agents with $u \ne v$. -/
def completeNetwork (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (ι × ι) :=
  Finset.univ.filter fun e => e.1 ≠ e.2

/-- PIN model parameters $(\mathcal{A}, \rho, P, \phi)$: the interaction probability satisfies
$0 \le \rho \le 1$, the mutation matrix $P = (P_{ij})_{i, j \in \mathcal{A}}$ is row-stochastic
(nonnegative entries and $\sum_j P_{ij} = 1$), and for every state $\ell$ the interaction matrix
$\phi(\ell) = (\phi_{ij}(\ell))_{i, j \in \mathcal{A}}$ is row-stochastic. Source: Como, Fagnani and
Zampieri, IEEE Trans. Automat. Control 71 (2026), Section II. -/
def IsPINParameters (ρ : ℝ) (P : Matrix A A ℝ) (φ : A → Matrix A A ℝ) : Prop :=
  0 ≤ ρ ∧ ρ ≤ 1 ∧ P ∈ rowStochastic ℝ A ∧ ∀ ℓ, φ ℓ ∈ rowStochastic ℝ A

omit [Fintype A] in
/-- The one-step transition probability of the PIN model with link set $\mathcal{E}$ on the agent
set $\mathcal{V}$ ($n = |\mathcal{V}|$, $m = |\mathcal{E}|$) and parameters $(\rho, P, \phi)$, from
the configuration $x \in \mathcal{A}^{\mathcal{V}}$ to the configuration $y$:
$$\frac{1 - \rho}{n} \sum_{u \in \mathcal{V}} [y_w = x_w \text{ for all } w \ne u]\, P_{x_u y_u}
  + \frac{\rho}{m} \sum_{(u, v) \in \mathcal{E}} [y_w = x_w \text{ for all } w \ne u]\,
  \phi_{x_u y_u}(x_v).$$
With probability $1 - \rho$ a uniformly chosen agent $u$ moves from state $i$ to state $j$ with
probability $P_{ij}$; with probability $\rho$ a uniformly chosen link $(u, v)$ is activated and
agent $u$ moves from state $i$ to state $j$ with probability $\phi_{ij}(\ell)$, where $\ell$ is the
state of agent $v$; all other agents keep their states. Lean's convention $a / 0 = 0$ applies when
$n$ or $m$ is $0$. Source: Como, Fagnani and Zampieri, IEEE Trans. Automat. Control 71 (2026),
Section II. -/
noncomputable def transitionProb (E : Finset (ι × ι)) (ρ : ℝ) (P : Matrix A A ℝ)
    (φ : A → Matrix A A ℝ) (x y : ι → A) : ℝ :=
  (1 - ρ) / Fintype.card ι *
      ∑ u, (if y = Function.update x u (y u) then P (x u) (y u) else 0) +
    ρ / E.card *
      ∑ e ∈ E, (if y = Function.update x e.1 (y e.1) then φ (x e.2) (x e.1) (y e.1) else 0)

/-- A stationary distribution of the PIN model with link set $\mathcal{E}$ and parameters
$(\rho, P, \phi)$: a probability vector $\mu$ on the configurations $\mathcal{A}^{\mathcal{V}}$
($\mu_x \ge 0$ and $\sum_x \mu_x = 1$) with $\sum_x \mu_x K(x, y) = \mu_y$ for every configuration
$y$, where $K$ is `transitionProb`; equivalently, a configuration distributed as $\mu$ at time
$0$ is distributed as $\mu$ at every later time. Source: Como, Fagnani and Zampieri, IEEE Trans.
Automat. Control 71 (2026), Section II. -/
def IsStationary (E : Finset (ι × ι)) (ρ : ℝ) (P : Matrix A A ℝ) (φ : A → Matrix A A ℝ)
    (μ : (ι → A) → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1 ∧ ∀ y, ∑ x, μ x * transitionProb E ρ P φ x y = μ y

omit [Fintype A] in
/-- The type $\theta(x)$ of a configuration $x \in \mathcal{A}^{\mathcal{V}}$: its empirical state
distribution $\theta_a(x) = |\{u \in \mathcal{V} : x_u = a\}| / n$ with $n = |\mathcal{V}|$. Source:
Como, Fagnani and Zampieri, IEEE Trans. Automat. Control 71 (2026), Section II. -/
noncomputable def empiricalType (x : ι → A) : A → ℝ :=
  fun a => ((Finset.univ.filter fun u => x u = a).card : ℝ) / Fintype.card ι

/-- The limit drift of PIN parameters $(\rho, P, \phi)$:
$$\bar{D}(\theta) = \Big((1 - \rho) P^{\top} + \rho \sum_{\ell \in \mathcal{A}} \theta_\ell\,
  \phi(\ell)^{\top} - I\Big) \theta,$$
the right-hand side of the mean-field ODE $\dot\theta = \bar{D}(\theta)$. Source: Como, Fagnani and
Zampieri, IEEE Trans. Automat. Control 71 (2026), Definition 1. -/
noncomputable def limitDrift (ρ : ℝ) (P : Matrix A A ℝ) (φ : A → Matrix A A ℝ) (θ : A → ℝ) :
    A → ℝ :=
  ((1 - ρ) • Pᵀ + ρ • ∑ ℓ, θ ℓ • (φ ℓ)ᵀ - 1) *ᵥ θ

/-- The derivative $\nabla V(\theta) \cdot \bar{D}(\theta)$ of a function $V$ on the simplex
$\mathcal{P}(\mathcal{A})$ along the limit drift $\bar{D}$ of PIN parameters $(\rho, P, \phi)$,
taken as the derivative of $V$ within $\mathcal{P}(\mathcal{A})$ at $\theta$ applied to
$\bar{D}(\theta)$. It depends only on the values of $V$ on the simplex. When $V$ is differentiable
within the simplex at $\theta$, all derivatives of $V$ within the simplex at $\theta$ agree on the
zero-sum vectors, and $\bar{D}(\theta)$ sums to zero for row-stochastic $P$ and $\phi(\ell)$ and
$\theta$ in the simplex; so for such parameters this is $\nabla V(\theta) \cdot \bar{D}(\theta)$ for
every continuously differentiable extension of $V$ to a neighbourhood of the simplex. -/
noncomputable def driftDerivative (V : (A → ℝ) → ℝ) (ρ : ℝ) (P : Matrix A A ℝ)
    (φ : A → Matrix A A ℝ) (θ : A → ℝ) : ℝ :=
  fderivWithin ℝ V (simplex A) θ (limitDrift ρ P φ θ)

/-- A mean-field Lyapunov function of PIN parameters $(\rho, P, \phi)$: a function
$V : \mathcal{P}(\mathcal{A}) \to \mathbb{R}_+$, differentiable on the simplex, with
$\nabla V(\theta) \cdot \bar{D}(\theta) \le 0$ for every $\theta \in \mathcal{P}(\mathcal{A})$
(`driftDerivative`). Source: Como, Fagnani and Zampieri, IEEE Trans. Automat. Control 71 (2026),
Definition 2. -/
def IsMeanFieldLyapunov (ρ : ℝ) (P : Matrix A A ℝ) (φ : A → Matrix A A ℝ) (V : (A → ℝ) → ℝ) :
    Prop :=
  DifferentiableOn ℝ V (simplex A) ∧ (∀ θ ∈ simplex A, 0 ≤ V θ) ∧
    ∀ θ ∈ simplex A, driftDerivative V ρ P φ θ ≤ 0

/-- The total mixing gap of a directed graph with link set $\mathcal{E}$ on the agent set
$\mathcal{V}$ ($n = |\mathcal{V}|$, $m = |\mathcal{E}|$):
$$W_{\mathcal{G}} = \max_{\mathcal{S}, \mathcal{U} \subseteq \mathcal{V},\
  \mathcal{S} \cap \mathcal{U} = \emptyset}
  \left| \frac{|\mathcal{E}_{\mathcal{S}\mathcal{U}}|}{m}
    - \frac{|\mathcal{S}|\,|\mathcal{U}|}{n(n-1)} \right|,$$
where $\mathcal{E}_{\mathcal{S}\mathcal{U}}$ is the set of links $(s, u) \in \mathcal{E}$ with
$s \in \mathcal{S}$ and $u \in \mathcal{U}$. Lean's convention $a / 0 = 0$ applies when $m = 0$ or
$n \le 1$, cases the source excludes. Source: Como, Fagnani and Zampieri, IEEE Trans. Automat.
Control 71 (2026), Definition 3. -/
noncomputable def totalMixingGap (E : Finset (ι × ι)) : ℝ :=
  (Finset.univ.filter fun p : Finset ι × Finset ι => Disjoint p.1 p.2).sup'
    ⟨(∅, ∅), by simp⟩ fun p =>
      |((E.filter fun e => e.1 ∈ p.1 ∧ e.2 ∈ p.2).card : ℝ) / E.card -
        (p.1.card * p.2.card : ℝ) / (Fintype.card ι * (Fintype.card ι - 1))|

/-- A sequence of directed graphs $\mathcal{G}_n$, the $n$-th on the agent set
$\{0, \dots, n - 1\}$ with link set $\mathcal{E}_n$, is asymptotically totally mixing (ATM) if its
total mixing gaps tend to zero: $W_{\mathcal{G}_n} \to 0$ as $n \to \infty$. Source: Como, Fagnani
and Zampieri, IEEE Trans. Automat. Control 71 (2026), Definition 4. -/
def IsAsymptoticallyTotallyMixing (E : ∀ n : ℕ, Finset (Fin n × Fin n)) : Prop :=
  Tendsto (fun n => totalMixingGap (E n)) atTop (𝓝 0)

/-- **Lyapunov concentration of stationary distributions of pairwise interaction network
models** (Como, Fagnani and Zampieri). Fix a finite state set $\mathcal{A}$, and write
$\mathcal{P}(\mathcal{A})$ for its probability simplex, $\theta(x)$ for the type of a configuration
$x$, $\bar{D}$ for the limit drift of PIN parameters $(\rho, P, \phi)$ ($0 \le \rho \le 1$, $P$ and
each $\phi(\ell)$ row-stochastic), and $\nabla V(\theta) \cdot \bar{D}(\theta)$ for the derivative
within the simplex of a function $V$ along $\bar{D}$. A $C^2$ function on the simplex is one that is
twice continuously differentiable within $\mathcal{P}(\mathcal{A})$ (Mathlib's `ContDiffOn ℝ 2`). In
the graph sequences below, the $n$-th graph has agent set $\{0, \dots, n - 1\}$; the networks and
stationary distributions are constrained only for $n \ge 2$, and the values at $n < 2$ do not
affect the limits. Then:

1. *(Erdős–Rényi graphs are ATM.)* Let $0 \le p_n \le 1$ with $n p_n \to \infty$, and on a
   probability space let $\mathcal{G}_n$ be random undirected graphs on $n$ agents, given as
   symmetric link sets without self-loops, such that for each $n$ the events
   $\{\{i, j\} \in \mathcal{G}_n\}$, $i < j$, are measurable, mutually independent and of
   probability $p_n$ (that is, $\mathcal{G}_n$ is an Erdős–Rényi graph $\mathcal{G}(n, p_n)$, with
   any joint law across $n$). Then almost surely $W_{\mathcal{G}_n} \to 0$.
2. *(Concentration.)* Let $\mathcal{G}_n$ be an ATM sequence of interaction networks (nonempty,
   without self-loops), let $\mu_n$ be a stationary distribution of the PIN model with parameters
   $(\rho, P, \phi)$ on $\mathcal{G}_n$ for every $n \ge 2$, and let
   $V : \mathcal{P}(\mathcal{A}) \to \mathbb{R}_+$ be a $C^2$ mean-field Lyapunov function
   ($\nabla V(\theta) \cdot \bar{D}(\theta) \le 0$ on $\mathcal{P}(\mathcal{A})$). Then for every
   $\delta > 0$,
   $\mu_n\{x : \nabla V(\theta(x)) \cdot \bar{D}(\theta(x)) > -\delta\} \to 1$ as $n \to \infty$.
3. *(Finite-$n$ bound on complete graphs.)* For every $C^2$ function
   $V : \mathcal{P}(\mathcal{A}) \to \mathbb{R}$ there is a constant $C$, depending only on $V$,
   such that for all PIN parameters $(\rho, P, \phi)$ with
   $\nabla V(\theta) \cdot \bar{D}(\theta) \le 0$ on $\mathcal{P}(\mathcal{A})$, every $n \ge 2$,
   every stationary distribution $\mu$ of the PIN model on the complete graph on $n$ agents and
   every $\delta > 0$,
   $\mu\{x : \nabla V(\theta(x)) \cdot \bar{D}(\theta(x)) > -\delta\} \ge 1 - C/(n\delta)$. As in
   the source's Corollary 1, $V$ need not be nonnegative.
4. *(Approximate Lyapunov functions.)* Fix $\rho$ and, for each $\alpha > 0$, PIN parameters
   $(\rho, P_\alpha, \phi_\alpha)$ with limit drift $\bar{D}_\alpha$ and a $C^2$ function
   $V_\alpha : \mathcal{P}(\mathcal{A}) \to \mathbb{R}$. Let $h : \mathcal{P}(\mathcal{A}) \to
   \mathbb{R}_+$ be continuous and $\zeta(\alpha) \ge 0$ with $\zeta(\alpha) \to 0$ as
   $\alpha \to 0^+$, and suppose
   $\nabla V_\alpha(\theta) \cdot \bar{D}_\alpha(\theta) \le -h(\theta) + \zeta(\alpha)$ for all
   $\alpha > 0$ and $\theta \in \mathcal{P}(\mathcal{A})$. Let $\mathcal{G}_n$ be an ATM sequence
   of interaction networks and $\mu_n^{(\alpha)}$ a stationary distribution of the PIN model with
   parameters $(\rho, P_\alpha, \phi_\alpha)$ on $\mathcal{G}_n$ for every $\alpha > 0$ and
   $n \ge 2$. Then for every $\delta > 0$,
   $\lim_{\alpha \to 0^+} \liminf_{n \to \infty} \mu_n^{(\alpha)}\{x : h(\theta(x)) < \delta\} = 1$.
   The source's family also has parameters at $\alpha = 0$, which the statement does not use.

Source: G. Como, F. Fagnani and S. Zampieri, "An Invariance Principle-Based Concentration Result
for Large-Scale Stochastic Pairwise Interaction Network Systems", IEEE Transactions on Automatic
Control 71 (2026), 5064–5079, https://doi.org/10.1109/tac.2026.3670758; numbering as in
arXiv:2410.22820v1: Proposition 1 (item 1), Theorem 1 (item 2), Corollary 1 (item 3) and
Theorem 2 (item 4). -/
theorem_wanted lyapunov_concentration_of_stationary_distributions :
    (∀ (Ω : Type u) [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] (p : ℕ → ℝ)
        (E : ∀ n : ℕ, Ω → Finset (Fin n × Fin n)),
        (∀ n, 0 ≤ p n ∧ p n ≤ 1) → Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop atTop →
        (∀ n ω (i j : Fin n), (i, i) ∉ E n ω ∧ ((i, j) ∈ E n ω → (j, i) ∈ E n ω)) →
        (∀ n (e : Fin n × Fin n), MeasurableSet {ω | e ∈ E n ω}) →
        (∀ n, iIndepSet (fun e : {e : Fin n × Fin n // e.1 < e.2} => {ω | e.1 ∈ E n ω}) ℙ) →
        (∀ n (e : Fin n × Fin n), e.1 < e.2 → ℙ.real {ω | e ∈ E n ω} = p n) →
        ∀ᵐ ω ∂ℙ, IsAsymptoticallyTotallyMixing fun n => E n ω) ∧
    (∀ (ρ : ℝ) (P : Matrix A A ℝ) (φ : A → Matrix A A ℝ) (E : ∀ n : ℕ, Finset (Fin n × Fin n))
        (μ : ∀ n : ℕ, (Fin n → A) → ℝ) (V : (A → ℝ) → ℝ),
        IsPINParameters ρ P φ → (∀ n, 2 ≤ n → IsInteractionNetwork (E n)) →
        IsAsymptoticallyTotallyMixing E → (∀ n, 2 ≤ n → IsStationary (E n) ρ P φ (μ n)) →
        ContDiffOn ℝ 2 V (simplex A) → IsMeanFieldLyapunov ρ P φ V →
        ∀ δ : ℝ, 0 < δ →
          Tendsto (fun n => ∑ x ∈ Finset.univ.filter
              (fun x : Fin n → A => -δ < driftDerivative V ρ P φ (empiricalType x)), μ n x)
            atTop (𝓝 1)) ∧
    (∀ V : (A → ℝ) → ℝ, ContDiffOn ℝ 2 V (simplex A) → ∃ C : ℝ,
        ∀ (ρ : ℝ) (P : Matrix A A ℝ) (φ : A → Matrix A A ℝ), IsPINParameters ρ P φ →
        (∀ θ ∈ simplex A, driftDerivative V ρ P φ θ ≤ 0) →
        ∀ n : ℕ, 2 ≤ n → ∀ μ : (Fin n → A) → ℝ, IsStationary (completeNetwork (Fin n)) ρ P φ μ →
        ∀ δ : ℝ, 0 < δ →
          1 - C / (n * δ) ≤ ∑ x ∈ Finset.univ.filter
              (fun x : Fin n → A => -δ < driftDerivative V ρ P φ (empiricalType x)), μ x) ∧
    (∀ (ρ : ℝ) (P : ℝ → Matrix A A ℝ) (φ : ℝ → A → Matrix A A ℝ) (V : ℝ → (A → ℝ) → ℝ)
        (h : (A → ℝ) → ℝ) (ζ : ℝ → ℝ) (E : ∀ n : ℕ, Finset (Fin n × Fin n))
        (μ : ℝ → ∀ n : ℕ, (Fin n → A) → ℝ),
        (∀ α, 0 < α → IsPINParameters ρ (P α) (φ α)) →
        (∀ α, 0 < α → ContDiffOn ℝ 2 (V α) (simplex A)) →
        (∀ θ ∈ simplex A, 0 ≤ h θ) → ContinuousOn h (simplex A) →
        (∀ α, 0 < α → 0 ≤ ζ α) → Tendsto ζ (𝓝[>] 0) (𝓝 0) →
        (∀ α, 0 < α → ∀ θ ∈ simplex A,
          driftDerivative (V α) ρ (P α) (φ α) θ ≤ -h θ + ζ α) →
        (∀ n, 2 ≤ n → IsInteractionNetwork (E n)) → IsAsymptoticallyTotallyMixing E →
        (∀ α, 0 < α → ∀ n, 2 ≤ n → IsStationary (E n) ρ (P α) (φ α) (μ α n)) →
        ∀ δ : ℝ, 0 < δ →
          Tendsto (fun α => liminf (fun n => ∑ x ∈ Finset.univ.filter
              (fun x : Fin n → A => h (empiricalType x) < δ), μ α n x) atTop)
            (𝓝[>] 0) (𝓝 1))

end WantedExt.Biology.Epidemiology.PairwiseInteractionConcentrationWanted
