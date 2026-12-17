/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Wanted: optimal growth and turnpike theory

Uzawa's steady-state growth theorem, the Radner–McKenzie turnpike theorem and the
Brock–Mirman stochastic optimal growth theorem.
-/

set_option autoImplicit false

namespace WantedExt.Economics.OptimalGrowthTurnpikeWanted

open MeasureTheory Filter

-- Marginal product of capital F_K(K, L, t).
private noncomputable def partialK (F : ℝ → ℝ → ℝ → ℝ) (K L t : ℝ) : ℝ :=
  deriv (fun K' => F K' L t) K

-- Marginal product of labor F_L(K, L, t).
private noncomputable def partialL (F : ℝ → ℝ → ℝ → ℝ) (K L t : ℝ) : ℝ :=
  deriv (fun L' => F K L' t) L

-- Harrod neutrality: F_K is the same at all dates and inputs with the same
-- capital-output ratio.
private def IsHarrodNeutral (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ K L t K' L' t', 0 < K → 0 < L → 0 < K' → 0 < L' →
    K / F K L t = K' / F K' L' t' → partialK F K L t = partialK F K' L' t'

-- Labor-augmenting technical change: F(K, L, t) = G(K, A(t) L) with G homogeneous of
-- degree one, A positive and A(0) = 1.
private def IsLaborAugmenting (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ (G : ℝ → ℝ → ℝ) (A : ℝ → ℝ), (∀ a x y, 0 < a → G (a * x) (a * y) = a * G x y) ∧
    (∀ t, 0 < A t) ∧ A 0 = 1 ∧ ∀ K L t, 0 < K → 0 < L → F K L t = G K (A t * L)

/-- **Uzawa's steady-state growth theorem.** Let $F(K, L, t)$ be a real function such
that, for every $t$: $F(K, L, t) > 0$ for all $K, L > 0$; $F(aK, aL, t) = a F(K, L, t)$ for
all $K, L, a > 0$; $(K, L) \mapsto F(K, L, t)$ is continuously differentiable on
$(0, \infty)^2$; and $K \mapsto F(K, L, t)$ is strictly concave on $(0, \infty)$ for every
$L > 0$. Write $F_K$ and $F_L$ for the partial derivatives of $F$ in $K$ and in $L$.

(1) (Jones–Scrimgeour.) Let $L_0 > 0$, $\delta \ge 0$, $K_0 > 0$, $Y_0 > 0$ and let
$n, g_Y, g_K, g_C, C_0$ be real; put $L(t) = L_0 e^{n t}$ and
$Y(t) = F(K(t), L(t), t)$. Suppose that, for every $t \ge 0$, $K(t) = K_0 e^{g_K t}$,
$C(t) = C_0 e^{g_C t}$, $Y(t) = Y_0 e^{g_Y t}$ and $0 < C(t) < Y(t)$, and that, for every
$t > 0$, $K$ is differentiable at $t$ with $\dot K(t) = Y(t) - C(t) - \delta K(t)$. Then
$g_Y = g_K = g_C$ and $Y(t) = F(K(t), e^{(g_Y - n) t} L(t), 0)$ for every $t \ge 0$.

(2) Suppose that, for every $L > 0$ and every $t$, $F_K(K, L, t) \to \infty$ as
$K \to 0^+$ and $F_K(K, L, t) \to 0$ as $K \to \infty$, and that $F_K(K, L, t) > 0$ and
$F_L(K, L, t) > 0$ for all $K, L > 0$ and every $t$. Then technical change is Harrod
neutral, meaning $F_K(K, L, t) = F_K(K', L', t')$ whenever $K, L, K', L' > 0$ and
$K / F(K, L, t) = K' / F(K', L', t')$, if and only if it is labor augmenting, meaning there
are a function $G$ with $G(ax, ay) = a G(x, y)$ for all $a > 0$ and all real $x, y$, and a
function $A$ with $A(t) > 0$ for every $t$ and $A(0) = 1$, such that
$F(K, L, t) = G(K, A(t) L)$ for all $K, L > 0$ and every $t$.

(3) This part concerns a separate function $G$, not $F$. Let $G$ satisfy
$G(ax, ay) = a G(x, y)$ for all $a > 0$ and all real $x, y$, and let
$\varphi(\kappa) = G(\kappa, 1)$ be continuous on $[0, \infty)$, continuously
differentiable on $(0, \infty)$ and strictly concave on $[0, \infty)$, with
$\varphi(0) = 0$, $\varphi'(\kappa) \to \infty$ as $\kappa \to 0^+$ and
$\varphi'(\kappa) \to 0$ as $\kappa \to \infty$. Let $0 < s < 1$, $\mu \ge 0$,
$n + \mu > 0$ and $L_0 > 0$, and put $L(t) = L_0 e^{n t}$ and $A(t) = e^{\mu t}$. Let $K$ be
continuous on $[0, \infty)$ with $K(0) > 0$, differentiable at every $t > 0$ with
$\dot K(t) = s\, G(K(t), A(t) L(t))$, and put $Y(t) = G(K(t), A(t) L(t))$. Then there is a
unique $\kappa^* > 0$ with $s\, \varphi(\kappa^*) = (n + \mu) \kappa^*$, and, as
$t \to \infty$, $K(t)/(A(t) L(t)) \to \kappa^*$, $K(t)/Y(t) \to s/(n + \mu)$,
$\dot K(t)/K(t) \to n + \mu$ and $\dot Y(t)/Y(t) \to n + \mu$.

Sources: H. Uzawa, "Neutral Inventions and the Stability of Growth Equilibrium", The Review
of Economic Studies 28(2) (1961), 117–124, https://doi.org/10.2307/2295709; Section 3,
Robinson's Theorem, p. 119, for part (2), and the Equilibrium Theorem and the Stability
Theorem, p. 123, for part (3). C. I. Jones and D. Scrimgeour, "A New Proof of Uzawa's
Steady-State Growth Theorem", The Review of Economics and Statistics 90(1) (2008), 180–182,
https://doi.org/10.1162/rest.90.1.180; Section II, Theorem 2.1 and its proof, p. 181, for
part (1). -/
public theorem_wanted uzawa_steady_state_growth
    (F : ℝ → ℝ → ℝ → ℝ) (hFpos : ∀ K L t, 0 < K → 0 < L → 0 < F K L t)
    (hFhom : ∀ K L t a, 0 < K → 0 < L → 0 < a → F (a * K) (a * L) t = a * F K L t)
    (hFC1 : ∀ t, ContDiffOn ℝ 1 (fun v : ℝ × ℝ => F v.1 v.2 t) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hFconc : ∀ L t, 0 < L → StrictConcaveOn ℝ (Set.Ioi 0) (fun K => F K L t)) :
    (∀ (K C : ℝ → ℝ) (L₀ n δ gY gK gC Y₀ K₀ C₀ : ℝ), 0 < L₀ → 0 ≤ δ → 0 < K₀ → 0 < Y₀ →
      (∀ t, 0 ≤ t → K t = K₀ * Real.exp (gK * t)) →
      (∀ t, 0 ≤ t → C t = C₀ * Real.exp (gC * t)) →
      (∀ t, 0 ≤ t → F (K t) (L₀ * Real.exp (n * t)) t = Y₀ * Real.exp (gY * t)) →
      (∀ t, 0 ≤ t → 0 < C t ∧ C t < F (K t) (L₀ * Real.exp (n * t)) t) →
      (∀ t, 0 < t →
        HasDerivAt K (F (K t) (L₀ * Real.exp (n * t)) t - C t - δ * K t) t) →
      gY = gK ∧ gK = gC ∧ ∀ t, 0 ≤ t → F (K t) (L₀ * Real.exp (n * t)) t =
        F (K t) (Real.exp ((gY - n) * t) * (L₀ * Real.exp (n * t))) 0) ∧
    ((∀ L t, 0 < L → Tendsto (fun K => partialK F K L t) (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
        Tendsto (fun K => partialK F K L t) atTop (nhds 0)) →
      (∀ K L t, 0 < K → 0 < L → 0 < partialK F K L t ∧ 0 < partialL F K L t) →
      (IsHarrodNeutral F ↔ IsLaborAugmenting F)) ∧
    ∀ (G : ℝ → ℝ → ℝ) (K : ℝ → ℝ) (s n μ L₀ : ℝ),
      (∀ a x y, 0 < a → G (a * x) (a * y) = a * G x y) →
      0 < s → s < 1 → 0 ≤ μ → 0 < n + μ → 0 < L₀ →
      ContinuousOn (fun κ => G κ 1) (Set.Ici 0) →
      ContDiffOn ℝ 1 (fun κ => G κ 1) (Set.Ioi 0) →
      StrictConcaveOn ℝ (Set.Ici 0) (fun κ => G κ 1) → G 0 1 = 0 →
      Tendsto (deriv (fun κ => G κ 1)) (nhdsWithin 0 (Set.Ioi 0)) atTop →
      Tendsto (deriv (fun κ => G κ 1)) atTop (nhds 0) →
      0 < K 0 → ContinuousOn K (Set.Ici 0) →
      (∀ t, 0 < t → HasDerivAt K
        (s * G (K t) (Real.exp (μ * t) * (L₀ * Real.exp (n * t)))) t) →
      ∃ κs : ℝ, 0 < κs ∧ s * G κs 1 = (n + μ) * κs ∧
        (∀ κ, 0 < κ → s * G κ 1 = (n + μ) * κ → κ = κs) ∧
        Tendsto (fun t => K t / (Real.exp (μ * t) * (L₀ * Real.exp (n * t)))) atTop
          (nhds κs) ∧
        Tendsto (fun t => K t / G (K t) (Real.exp (μ * t) * (L₀ * Real.exp (n * t))))
          atTop (nhds (s / (n + μ))) ∧
        Tendsto (fun t => deriv K t / K t) atTop (nhds (n + μ)) ∧
        Tendsto (fun t => deriv (fun t' => G (K t') (Real.exp (μ * t') *
          (L₀ * Real.exp (n * t')))) t /
          G (K t) (Real.exp (μ * t) * (L₀ * Real.exp (n * t)))) atTop (nhds (n + μ))

-- A von Neumann technology: a closed convex cone of nonnegative input-output pairs in which
-- zero input gives zero output.
private def IsTechnology {m : ℕ} (T : Set ((Fin m → ℝ) × (Fin m → ℝ))) : Prop :=
  IsClosed T ∧ Convex ℝ T ∧ (∀ z ∈ T, ∀ c : ℝ, 0 ≤ c → c • z ∈ T) ∧
    (∀ z ∈ T, 0 ≤ z.1 ∧ 0 ≤ z.2) ∧ ∀ y, ((0 : Fin m → ℝ), y) ∈ T → y = 0

-- A von Neumann ray (xbar, lam, pbar) of T.
private def IsVonNeumannRay {m : ℕ} (T : Set ((Fin m → ℝ) × (Fin m → ℝ)))
    (xbar : Fin m → ℝ) (lam : ℝ) (pbar : Fin m → ℝ) : Prop :=
  0 ≤ xbar ∧ xbar ≠ 0 ∧ 0 < lam ∧ (xbar, lam • xbar) ∈ T ∧ 0 ≤ pbar ∧
    (∀ z ∈ T, dotProduct pbar z.2 ≤ lam * dotProduct pbar z.1) ∧ 0 < dotProduct pbar xbar

-- The von Neumann facet of T at the ray prices.
private def vonNeumannFacet {m : ℕ} (T : Set ((Fin m → ℝ) × (Fin m → ℝ))) (lam : ℝ)
    (pbar : Fin m → ℝ) : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  {z | z ∈ T ∧ dotProduct pbar z.2 = lam * dotProduct pbar z.1}

-- Strictness of the ray: strict value loss off the ray.
private def IsStrictRay {m : ℕ} (T : Set ((Fin m → ℝ) × (Fin m → ℝ))) (xbar : Fin m → ℝ)
    (lam : ℝ) (pbar : Fin m → ℝ) : Prop :=
  ∀ z ∈ T, (∀ c : ℝ, z ≠ (c • xbar, c • (lam • xbar))) →
    dotProduct pbar z.2 < lam * dotProduct pbar z.1

-- Angular distance in the maximum norm.
private noncomputable def angularDistance {m : ℕ} (x xbar : Fin m → ℝ) : ℝ :=
  ‖(‖x‖)⁻¹ • x - (‖xbar‖)⁻¹ • xbar‖

-- A program of length N from x₀.
private def IsProgram {m : ℕ} (T : Set ((Fin m → ℝ) × (Fin m → ℝ))) (x₀ : Fin m → ℝ)
    (N : ℕ) (x : ℕ → Fin m → ℝ) : Prop :=
  x 0 = x₀ ∧ ∀ t, t < N → (x t, x (t + 1)) ∈ T

-- A program of length N maximizing the final valuation.
private def IsOptimalProgram {m : ℕ} (T : Set ((Fin m → ℝ) × (Fin m → ℝ)))
    (u : (Fin m → ℝ) → ℝ) (x₀ : Fin m → ℝ) (N : ℕ) (x : ℕ → Fin m → ℝ) : Prop :=
  IsProgram T x₀ N x ∧ ∀ x', IsProgram T x₀ N x' → u (x' N) ≤ u (x N)

open Classical in
-- The turnpike property, with a bound independent of the horizon.
private def TurnpikeProperty {m : ℕ} (T : Set ((Fin m → ℝ) × (Fin m → ℝ)))
    (u : (Fin m → ℝ) → ℝ) (x₀ xbar : Fin m → ℝ) : Prop :=
  ∀ ε > 0, ∃ Nε : ℕ, ∀ (N : ℕ) (x : ℕ → Fin m → ℝ), IsOptimalProgram T u x₀ N x →
    ((Finset.range (N + 1)).filter
      (fun t => x t = 0 ∨ ε ≤ angularDistance (x t) xbar)).card ≤ Nε

-- A generalized Leontief technology with free disposal.
private def IsGeneralizedLeontief {m : ℕ} (T : Set ((Fin m → ℝ) × (Fin m → ℝ))) : Prop :=
  ∃ (J : ℕ) (a : Fin J → Fin m → ℝ) (b : Fin J → ℝ) (o : Fin J → Fin m),
    (∀ j, 0 ≤ a j ∧ 0 < b j) ∧
    T = {z | ∃ w : Fin J → ℝ, 0 ≤ w ∧ (∀ i, ∑ j, w j * a j i ≤ z.1 i) ∧
      ∀ i, 0 ≤ z.2 i ∧ z.2 i ≤ ∑ j ∈ Finset.univ.filter (fun j => o j = i), w j * b j}

-- Facet stability: every infinite nonzero path in the facet converges to the ray.
private def IsFacetStable {m : ℕ} (F : Set ((Fin m → ℝ) × (Fin m → ℝ)))
    (xbar : Fin m → ℝ) : Prop :=
  ∀ x : ℕ → Fin m → ℝ, (∀ t, (x t, x (t + 1)) ∈ F) → (∀ t, x t ≠ 0) →
    Tendsto (fun t => angularDistance (x t) xbar) atTop (nhds 0)

/-- **Radner–McKenzie turnpike theorem.** Let $T \subseteq \mathbb{R}^m \times \mathbb{R}^m$
be a technology: a closed convex cone of input–output pairs $(x, y)$ with $x \ge 0$ and
$y \ge 0$, in which zero input gives zero output, that is, $(0, y) \in T$ implies $y = 0$.
Let $(\bar x, \lambda, \bar p)$ be a von Neumann ray of $T$: $\bar x \ge 0$, $\bar x \ne 0$,
$\lambda > 0$, $(\bar x, \lambda \bar x) \in T$, $\bar p \ge 0$,
$\bar p \cdot y \le \lambda\, \bar p \cdot x$ for every $(x, y) \in T$, and
$\bar p \cdot \bar x > 0$. Let the final valuation $u : \mathbb{R}^m \to \mathbb{R}$ be
continuous, with $u(x) \ge 0$ and $u(c x) = c\, u(x)$ for all $x \ge 0$ and $c \ge 0$, with
$u(\bar x) > 0$, and with $u(x) \le K\, \bar p \cdot x$ for all $x \ge 0$, for some $K > 0$.
A program of length $N$ from $x_0$ is a sequence $(x_t)$ with first term $x_0$ and
$(x_t, x_{t+1}) \in T$ for every $t < N$. Suppose some program of some length $N_0$ from
$x_0$ ends at $x_{N_0} = \gamma \bar x$ with $\gamma > 0$. For nonzero $x$ write
$d(x, \bar x) = \lVert x / \lVert x \rVert - \bar x / \lVert \bar x \rVert \rVert$, where
$\lVert x \rVert = \max_i |x_i|$. The turnpike property says: for every $\varepsilon > 0$
there is $N_\varepsilon$ such that, for every horizon $N$ and every program $(x_t)$ of
length $N$ from $x_0$ that maximizes $u(x_N)$ among programs of length $N$ from $x_0$, at
most $N_\varepsilon$ dates $t \in \{0, \dots, N\}$ have $x_t = 0$ or
$d(x_t, \bar x) \ge \varepsilon$. Then the turnpike property holds in each of two cases.
(1) (Radner.) The ray is strict: $\bar p \cdot y < \lambda\, \bar p \cdot x$ for every
$(x, y) \in T$ that is not of the form $(c \bar x, c \lambda \bar x)$ with $c$ real.
(2) (McKenzie.) $T$ is generalized Leontief, and its von Neumann facet
$\{(x, y) \in T : \bar p \cdot y = \lambda\, \bar p \cdot x\}$ is stable. Here $T$ is
generalized Leontief if there are finitely many processes $j$, each with an input vector
$a_j \ge 0$, an output level $b_j > 0$ and an output good $o_j$, such that $T$ is the set of
pairs $(x, y)$ for which some intensity vector $w \ge 0$ has $\sum_j w_j a_{j,i} \le x_i$
and $0 \le y_i \le \sum_{j : o_j = i} w_j b_j$ for every good $i$; and the facet is stable if
every sequence $(x_t)_{t \ge 0}$ with $(x_t, x_{t+1})$ in the facet and $x_t \ne 0$ for
every $t$ has $d(x_t, \bar x) \to 0$.

Sources: R. Radner, "Paths of Economic Growth that are Optimal with Regard only to Final
States: A Turnpike Theorem", The Review of Economic Studies 28(2) (1961), 98–104,
https://doi.org/10.2307/2295707; Section 5, Theorem, p. 101, with its proof,
pp. 102–103, for part (1). L. W. McKenzie, "Turnpike Theorems for a Generalized Leontief
Model", Econometrica 31(1/2) (1963), 165–180, https://doi.org/10.2307/1910955; the turnpike
theorem for the von Neumann facet, theorem number and page not yet located, for part (2)
(not read; unverified). -/
public theorem_wanted radner_mckenzie_turnpike
    {m : ℕ} (T : Set ((Fin m → ℝ) × (Fin m → ℝ))) (hT : IsTechnology T)
    (xbar : Fin m → ℝ) (lam : ℝ) (pbar : Fin m → ℝ) (hray : IsVonNeumannRay T xbar lam pbar)
    (u : (Fin m → ℝ) → ℝ) (hu : Continuous u) (hu₀ : ∀ x, 0 ≤ x → 0 ≤ u x)
    (huhom : ∀ x (c : ℝ), 0 ≤ x → 0 ≤ c → u (c • x) = c * u x) (hux : 0 < u xbar)
    (K : ℝ) (hK : 0 < K) (huK : ∀ x, 0 ≤ x → u x ≤ K * dotProduct pbar x)
    (x₀ : Fin m → ℝ) (hx₀ : ∃ (N₀ : ℕ) (x : ℕ → Fin m → ℝ) (γ : ℝ), 0 < γ ∧
      IsProgram T x₀ N₀ x ∧ x N₀ = γ • xbar) :
    (IsStrictRay T xbar lam pbar → TurnpikeProperty T u x₀ xbar) ∧
    (IsGeneralizedLeontief T → IsFacetStable (vonNeumannFacet T lam pbar) xbar →
      TurnpikeProperty T u x₀ xbar)

-- Output under a plan c on a shock history.
private noncomputable def planOutput (f : ℝ → ℝ → ℝ) (x₀ : ℝ)
    (c : (t : ℕ) → (Fin t → ℝ) → ℝ) : (t : ℕ) → (Fin t → ℝ) → ℝ
  | 0, _ => x₀
  | t + 1, h => f (planOutput f x₀ c t (Fin.init h) - c t (Fin.init h)) (h (Fin.last t))

-- Feasible plans: measurable in past shocks in [a, b], with 0 ≤ c_t ≤ x_t there.
private def IsFeasiblePlan (a b : ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ)
    (c : (t : ℕ) → (Fin t → ℝ) → ℝ) : Prop :=
  ∀ t, Measurable (fun r : Fin t → Set.Icc a b => c t (fun i => (r i).1)) ∧
    ∀ h : Fin t → ℝ, (∀ i, h i ∈ Set.Icc a b) →
      0 ≤ c t h ∧ c t h ≤ planOutput f x₀ c t h

-- Expected discounted utility under iid shocks with law ν.
private noncomputable def expectedUtility (u : ℝ → ℝ) (β : ℝ) (ν : Measure ℝ) [SigmaFinite ν]
    (c : (t : ℕ) → (Fin t → ℝ) → ℝ) : ℝ :=
  ∑' t, β ^ t * ∫ h, u (c t h) ∂(Measure.pi fun _ : Fin t => ν)

-- Optimal plans: feasible and maximizing expected discounted utility.
private def IsOptimalPlan (u : ℝ → ℝ) (β : ℝ) (ν : Measure ℝ) [SigmaFinite ν] (a b : ℝ)
    (f : ℝ → ℝ → ℝ) (x₀ : ℝ) (c : (t : ℕ) → (Fin t → ℝ) → ℝ) : Prop :=
  IsFeasiblePlan a b f x₀ c ∧
    ∀ c', IsFeasiblePlan a b f x₀ c' → expectedUtility u β ν c' ≤ expectedUtility u β ν c

-- Output under the stationary policy g.
private noncomputable def policyOutput (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (x₀ : ℝ) :
    (t : ℕ) → (Fin t → ℝ) → ℝ
  | 0, _ => x₀
  | t + 1, h => f (policyOutput f g x₀ t (Fin.init h) -
      g (policyOutput f g x₀ t (Fin.init h))) (h (Fin.last t))

-- The plan generated by the stationary policy g.
private noncomputable def stationaryPlan (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (x₀ : ℝ) :
    (t : ℕ) → (Fin t → ℝ) → ℝ :=
  fun t h => g (policyOutput f g x₀ t h)

-- A stationary law for the output process under g.
private def IsStationaryLaw (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (ν law : Measure ℝ) : Prop :=
  ∀ S, MeasurableSet S → law S = ∫⁻ x, ν {r | f (x - g x) r ∈ S} ∂law

/-- **Brock–Mirman stochastic optimal growth theorem.** Let $0 < \beta < 1$ and
$0 < a \le b$. Let $\nu$ be a probability measure on $\mathbb{R}$, the common law of
independent shocks, with $\nu(\mathbb{R} \setminus [a, b]) = 0$, and
$\nu((a - \varepsilon, a + \varepsilon)) > 0$ and $\nu((b - \varepsilon, b + \varepsilon)) > 0$
for every $\varepsilon > 0$. Let the utility $u$ be continuous on $[0, \infty)$, bounded on
$[0, \infty)$, continuously differentiable on $(0, \infty)$, and strictly increasing and
strictly concave on $[0, \infty)$, with $u'(c) \to \infty$ as $c \to 0^+$. Let the
technology $f(k, r)$ be jointly continuous on $[0, \infty) \times [a, b]$ and nondecreasing in
$r$ on $[a, b]$ for each $k \ge 0$, and, for each $r \in [a, b]$, let $f(\cdot, r)$ be
continuously differentiable on $(0, \infty)$, strictly increasing and strictly concave on
$[0, \infty)$, with $f(0, r) = 0$, $f_k(k, r) \to \infty$ as $k \to 0^+$ and
$f_k(k, r) \to 0$ as $k \to \infty$. A plan gives consumption $c_t$ at each date $t$ as a
function of the shocks $r_0, \dots, r_{t-1}$, with output $x_{t+1} = f(x_t - c_t, r_t)$ from
initial output $x_0$; it is feasible if each $c_t$ is measurable on shock histories in
$[a, b]^t$ and $0 \le c_t \le x_t$ on every such history, and optimal if it is feasible and
maximizes $\sum_{t \ge 0} \beta^t\, \mathbb{E}[u(c_t)]$ among feasible plans. Then there is a
function $g$, continuous on $(0, \infty)$, with $0 < g(x) < x$ for every $x > 0$ and with $g$
and $x \mapsto x - g(x)$ strictly increasing on $(0, \infty)$, such that:
(1) for every $x_0 > 0$, the stationary plan $c_t = g(x_t)$ is optimal, and every optimal
plan agrees with it at every date for almost every shock history;
(2) for every $x > 0$,
$u'(g(x)) = \beta \int u'(g(f(x - g(x), r)))\, f_k(x - g(x), r)\, d\nu(r)$;
(3) if $x_a$ is the least positive fixed point of $x \mapsto f(x - g(x), a)$, $x_b$ is the
greatest positive fixed point of $x \mapsto f(x - g(x), b)$, and either
(i) $x_a < x_b$, $f(x - g(x), a) < x$ for every $x > x_a$, and $x < f(x - g(x), b)$ for every
$x$ with $0 < x < x_b$, or
(ii) there are $\hat x \in [x_a, x_b]$, an integer $N \ge 1$ and $\varepsilon > 0$ such that
output under $g$ started at $x_a$ lies in $[\hat x, x_b]$ at date $N$ with probability at
least $\varepsilon$, and output under $g$ started at $x_b$ lies in $[x_a, \hat x]$ at date $N$
with probability at least $\varepsilon$,
then there is exactly one probability measure $\pi$ with $\pi((-\infty, 0]) = 0$ that is
stationary for $x' = f(x - g(x), r)$, that is,
$\pi(S) = \int \nu(\{r : f(x - g(x), r) \in S\})\, d\pi(x)$ for every measurable $S$, and,
from every $x_0 > 0$, $\mathbb{E}[\phi(x_t)] \to \int \phi\, d\pi$ for every bounded
continuous $\phi$, where $x_t$ is output under $g$.

Sources: W. A. Brock and L. J. Mirman, "Optimal economic growth and uncertainty: The
discounted case", Journal of Economic Theory 4(3) (1972), 479–513,
https://doi.org/10.1016/0022-0531(72)90135-4; Section 1, Lemmas 1.1 and 1.2, for parts (1)
and (2), and Section 4, Theorem 4.1, for part (3) under alternative (i) (not read;
unverified). N. L. Stokey, R. E. Lucas, Jr., and E. C. Prescott, Recursive Methods in
Economic Dynamics, Harvard University Press (1989), https://doi.org/10.2307/j.ctvjnrt76;
Chapter 9, Theorem 9.8, for stochastic dynamic programming, and Chapter 12, Theorem 12.12,
for part (3) under alternative (ii) (not read; unverified). -/
public theorem_wanted brock_mirman_stochastic_optimal_growth
    (β a b : ℝ) (hβ₀ : 0 < β) (hβ₁ : β < 1) (ha : 0 < a) (hab : a ≤ b)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hνab : ν ((Set.Icc a b)ᶜ) = 0)
    (hνa : ∀ ε > 0, 0 < ν (Set.Ioo (a - ε) (a + ε)))
    (hνb : ∀ ε > 0, 0 < ν (Set.Ioo (b - ε) (b + ε)))
    (u : ℝ → ℝ) (hucont : ContinuousOn u (Set.Ici 0))
    (hubdd : ∃ B, ∀ c, 0 ≤ c → |u c| ≤ B) (hu : ContDiffOn ℝ 1 u (Set.Ioi 0))
    (humono : StrictMonoOn u (Set.Ici 0)) (huconc : StrictConcaveOn ℝ (Set.Ici 0) u)
    (huinada : Tendsto (deriv u) (nhdsWithin 0 (Set.Ioi 0)) atTop)
    (f : ℝ → ℝ → ℝ)
    (hfcont : ContinuousOn (fun v : ℝ × ℝ => f v.1 v.2) (Set.Ici 0 ×ˢ Set.Icc a b))
    (hfmono : ∀ k, 0 ≤ k → MonotoneOn (f k) (Set.Icc a b))
    (hf : ∀ r ∈ Set.Icc a b, ContDiffOn ℝ 1 (fun k => f k r) (Set.Ioi 0) ∧
      StrictMonoOn (fun k => f k r) (Set.Ici 0) ∧
      StrictConcaveOn ℝ (Set.Ici 0) (fun k => f k r) ∧ f 0 r = 0 ∧
      Tendsto (deriv (fun k => f k r)) (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
      Tendsto (deriv (fun k => f k r)) atTop (nhds 0)) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Set.Ioi 0) ∧ (∀ x, 0 < x → 0 < g x ∧ g x < x) ∧
      StrictMonoOn g (Set.Ioi 0) ∧ StrictMonoOn (fun x => x - g x) (Set.Ioi 0) ∧
      (∀ x₀, 0 < x₀ → IsOptimalPlan u β ν a b f x₀ (stationaryPlan f g x₀) ∧
        ∀ c, IsOptimalPlan u β ν a b f x₀ c → ∀ t,
          ∀ᵐ h ∂(Measure.pi fun _ : Fin t => ν), c t h = stationaryPlan f g x₀ t h) ∧
      (∀ x, 0 < x → deriv u (g x) =
        β * ∫ r, deriv u (g (f (x - g x) r)) * deriv (fun k => f k r) (x - g x) ∂ν) ∧
      ∀ xa xb : ℝ, IsLeast {x | 0 < x ∧ f (x - g x) a = x} xa →
        IsGreatest {x | 0 < x ∧ f (x - g x) b = x} xb →
        ((xa < xb ∧ (∀ x, xa < x → f (x - g x) a < x) ∧
            ∀ x, 0 < x → x < xb → x < f (x - g x) b) ∨
          ∃ xhat ∈ Set.Icc xa xb, ∃ N : ℕ, 1 ≤ N ∧ ∃ ε > 0,
            ENNReal.ofReal ε ≤ (Measure.pi fun _ : Fin N => ν)
              {h | policyOutput f g xa N h ∈ Set.Icc xhat xb} ∧
            ENNReal.ofReal ε ≤ (Measure.pi fun _ : Fin N => ν)
              {h | policyOutput f g xb N h ∈ Set.Icc xa xhat}) →
        ∃ law : Measure ℝ, IsProbabilityMeasure law ∧ law (Set.Iic 0) = 0 ∧
          IsStationaryLaw f g ν law ∧
          (∀ law' : Measure ℝ, IsProbabilityMeasure law' → law' (Set.Iic 0) = 0 →
            IsStationaryLaw f g ν law' → law' = law) ∧
          ∀ x₀, 0 < x₀ → ∀ φ : ℝ → ℝ, Continuous φ → (∃ C, ∀ x, |φ x| ≤ C) →
            Tendsto (fun t => ∫ h, φ (policyOutput f g x₀ t h)
              ∂(Measure.pi fun _ : Fin t => ν)) atTop (nhds (∫ x, φ x ∂law))

end WantedExt.Economics.OptimalGrowthTurnpikeWanted
