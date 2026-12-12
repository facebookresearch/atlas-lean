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
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Wanted: optimal growth and turnpike theory

Uzawa's steady-state growth theorem, the Radner–McKenzie turnpike theorem and the
Brock–Mirman stochastic optimal growth theorem.
-/

@[expose] public section

namespace WantedExt.Economics.OptimalGrowthTurnpikeWanted

open MeasureTheory Filter

/-- Marginal product of capital `F_K(K, L, t)`
(Uzawa 1961, https://doi.org/10.2307/2295709). -/
noncomputable def partialK (F : ℝ → ℝ → ℝ → ℝ) (K L t : ℝ) : ℝ :=
  deriv (fun K' => F K' L t) K

/-- Marginal product of labor `F_L(K, L, t)`
(Uzawa 1961, https://doi.org/10.2307/2295709). -/
noncomputable def partialL (F : ℝ → ℝ → ℝ → ℝ) (K L t : ℝ) : ℝ :=
  deriv (fun L' => F K L' t) L

/-- Harrod neutrality: `F_K` is the same at all dates and inputs with the same
capital–output ratio `K / Y` (Uzawa 1961, https://doi.org/10.2307/2295709). -/
def IsHarrodNeutral (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ K L t K' L' t', 0 < K → 0 < L → 0 < K' → 0 < L' →
    K / F K L t = K' / F K' L' t' → partialK F K L t = partialK F K' L' t'

/-- Labor-augmenting technical change: `F(K, L, t) = G(K, A(t) L)` with `G` homogeneous
of degree one, `A > 0` and `A(0) = 1` (Uzawa 1961, https://doi.org/10.2307/2295709). -/
def IsLaborAugmenting (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ (G : ℝ → ℝ → ℝ) (A : ℝ → ℝ), (∀ a x y, 0 < a → G (a * x) (a * y) = a * G x y) ∧
    (∀ t, 0 < A t) ∧ A 0 = 1 ∧ ∀ K L t, 0 < K → 0 < L → F K L t = G K (A t * L)

/-- **Uzawa's steady-state growth theorem.** For `F` positive, continuously
differentiable, homogeneous of degree one in `(K, L)` and strictly concave in `K`:
(1) (Jones–Scrimgeour) if `L = L₀ e^{nt}`, `K̇ = Y - C - δK`, and `Y, K, C` grow at
constant rates `g_Y, g_K, g_C` with `0 < C < Y`, then `g_Y = g_K = g_C = g` and
`Y(t) = F(K(t), e^{(g - n)t} L(t), 0)`, labor-augmenting with `G = F(·, ·, 0)`, `A₀ = 1`;
(2) under `F_K, F_L > 0` and the boundary conditions on `F_K`, technical change is
Harrod neutral iff it is labor augmenting; (3) with `A(t) = e^{μt}`, constant saving
`s ∈ (0, 1)` and `n + μ > 0`, `κ = K / (A L)` converges to the unique `κ* > 0` with
`s g(κ*) = (n + μ) κ*`, the capital–output ratio tends to `s / (n + μ)` and capital
and output grow at the rate `n + μ` in the limit.

Sources: H. Uzawa, The Review of Economic Studies 28(2) (1961), 117–124,
https://doi.org/10.2307/2295709; C. I. Jones and D. Scrimgeour, The Review of Economics
and Statistics 90(1) (2008), 180–182, https://doi.org/10.1162/rest.90.1.180. -/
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

/-- Value `∑ i, p i * x i` of the stock `x` at prices `p`
(Radner 1961, https://doi.org/10.2307/2295707). -/
noncomputable def stockValue {m : ℕ} (p x : Fin m → ℝ) : ℝ :=
  ∑ i, p i * x i

/-- A von Neumann technology: a closed convex cone of nonnegative input–output pairs with
`(0, y) ∈ T → y = 0` (Radner 1961, https://doi.org/10.2307/2295707). -/
def IsTechnology {m : ℕ} (T : Set ((Fin m → ℝ) × (Fin m → ℝ))) : Prop :=
  IsClosed T ∧ Convex ℝ T ∧ (∀ z ∈ T, ∀ c : ℝ, 0 ≤ c → c • z ∈ T) ∧
    (∀ z ∈ T, 0 ≤ z.1 ∧ 0 ≤ z.2) ∧ ∀ y, ((0 : Fin m → ℝ), y) ∈ T → y = 0

/-- A von Neumann ray `(x̄, λ, p̄)`: `x̄ ≥ 0`, `x̄ ≠ 0`, `λ > 0`, `(x̄, λ x̄) ∈ T`, `p̄ ≥ 0`,
`p̄ · y ≤ λ p̄ · x` on `T` and `p̄ · x̄ > 0` (Radner 1961, https://doi.org/10.2307/2295707). -/
def IsVonNeumannRay {m : ℕ} (T : Set ((Fin m → ℝ) × (Fin m → ℝ)))
    (xbar : Fin m → ℝ) (lam : ℝ) (pbar : Fin m → ℝ) : Prop :=
  0 ≤ xbar ∧ xbar ≠ 0 ∧ 0 < lam ∧ (xbar, lam • xbar) ∈ T ∧ 0 ≤ pbar ∧
    (∀ z ∈ T, stockValue pbar z.2 ≤ lam * stockValue pbar z.1) ∧ 0 < stockValue pbar xbar

/-- The von Neumann facet `{(x, y) ∈ T | p̄ · y = λ p̄ · x}`
(McKenzie 1963, https://doi.org/10.2307/1910955). -/
def vonNeumannFacet {m : ℕ} (T : Set ((Fin m → ℝ) × (Fin m → ℝ))) (lam : ℝ)
    (pbar : Fin m → ℝ) : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  {z | z ∈ T ∧ stockValue pbar z.2 = lam * stockValue pbar z.1}

/-- Strictness: `p̄ · y < λ p̄ · x` for every pair in `T` not a multiple of `(x̄, λ x̄)`
(Radner 1961, https://doi.org/10.2307/2295707). -/
def IsStrictRay {m : ℕ} (T : Set ((Fin m → ℝ) × (Fin m → ℝ))) (xbar : Fin m → ℝ)
    (lam : ℝ) (pbar : Fin m → ℝ) : Prop :=
  ∀ z ∈ T, (∀ c : ℝ, z ≠ (c • xbar, c • (lam • xbar))) →
    stockValue pbar z.2 < lam * stockValue pbar z.1

/-- Angular distance `‖x / ‖x‖ - x̄ / ‖x̄‖‖`
(Radner 1961, https://doi.org/10.2307/2295707). -/
noncomputable def angularDistance {m : ℕ} (x xbar : Fin m → ℝ) : ℝ :=
  ‖(‖x‖)⁻¹ • x - (‖xbar‖)⁻¹ • xbar‖

/-- A program of length `N` from `x₀`: `x 0 = x₀` and `(x_t, x_{t+1}) ∈ T` for `t < N`
(Radner 1961, https://doi.org/10.2307/2295707). -/
def IsProgram {m : ℕ} (T : Set ((Fin m → ℝ) × (Fin m → ℝ))) (x₀ : Fin m → ℝ) (N : ℕ)
    (x : ℕ → Fin m → ℝ) : Prop :=
  x 0 = x₀ ∧ ∀ t, t < N → (x t, x (t + 1)) ∈ T

/-- A program of length `N` maximizing the final valuation `u(x_N)`
(Radner 1961, https://doi.org/10.2307/2295707). -/
def IsOptimalProgram {m : ℕ} (T : Set ((Fin m → ℝ) × (Fin m → ℝ)))
    (u : (Fin m → ℝ) → ℝ) (x₀ : Fin m → ℝ) (N : ℕ) (x : ℕ → Fin m → ℝ) : Prop :=
  IsProgram T x₀ N x ∧ ∀ x', IsProgram T x₀ N x' → u (x' N) ≤ u (x N)

open Classical in
/-- The turnpike property: for every `ε > 0` there is `N_ε`, independent of the horizon,
bounding the number of dates `t ≤ N` with `x_t = 0` or `d(x_t, x̄) ≥ ε` on every optimal
program (Radner 1961, https://doi.org/10.2307/2295707). -/
def TurnpikeProperty {m : ℕ} (T : Set ((Fin m → ℝ) × (Fin m → ℝ)))
    (u : (Fin m → ℝ) → ℝ) (x₀ xbar : Fin m → ℝ) : Prop :=
  ∀ ε > 0, ∃ Nε : ℕ, ∀ (N : ℕ) (x : ℕ → Fin m → ℝ), IsOptimalProgram T u x₀ N x →
    ((Finset.range (N + 1)).filter
      (fun t => x t = 0 ∨ ε ≤ angularDistance (x t) xbar)).card ≤ Nε

/-- A generalized Leontief technology: generated by finitely many processes `j`, each
using inputs `a_j ≥ 0` and producing `b_j > 0` units of the single good `o_j`, with free
disposal (McKenzie 1963, https://doi.org/10.2307/1910955). -/
def IsGeneralizedLeontief {m : ℕ} (T : Set ((Fin m → ℝ) × (Fin m → ℝ))) : Prop :=
  ∃ (J : ℕ) (a : Fin J → Fin m → ℝ) (b : Fin J → ℝ) (o : Fin J → Fin m),
    (∀ j, 0 ≤ a j ∧ 0 < b j) ∧
    T = {z | ∃ w : Fin J → ℝ, 0 ≤ w ∧ (∀ i, ∑ j, w j * a j i ≤ z.1 i) ∧
      ∀ i, 0 ≤ z.2 i ∧ z.2 i ≤ ∑ j ∈ Finset.univ.filter (fun j => o j = i), w j * b j}

/-- McKenzie's facet stability: every infinite path `(x_{t-1}, x_t)` in the facet with
all `x_t ≠ 0` converges to the ray, `d(x_t, x̄) → 0`
(McKenzie 1963, https://doi.org/10.2307/1910955). -/
def IsFacetStable {m : ℕ} (F : Set ((Fin m → ℝ) × (Fin m → ℝ))) (xbar : Fin m → ℝ) :
    Prop :=
  ∀ x : ℕ → Fin m → ℝ, (∀ t, (x t, x (t + 1)) ∈ F) → (∀ t, x t ≠ 0) →
    Tendsto (fun t => angularDistance (x t) xbar) atTop (nhds 0)

/-- **Radner–McKenzie turnpike theorem.** For a technology `T` with von Neumann ray
`(x̄, λ, p̄)`, a continuous, nonnegative, degree-one homogeneous final valuation `u` with
`u(x̄) > 0` and `u(x) ≤ K p̄ · x`, and initial stocks from which some program reaches a
positive multiple of `x̄`: if the ray is strict (Radner), or if `T` is generalized
Leontief and its von Neumann facet satisfies McKenzie's facet stability condition
(ruling out cycles in the facet), then the turnpike property holds.

Sources: R. Radner, The Review of Economic Studies 28(2) (1961), 98–104,
https://doi.org/10.2307/2295707; L. W. McKenzie, Econometrica 31(1/2) (1963), 165–180,
https://doi.org/10.2307/1910955. -/
public theorem_wanted radner_mckenzie_turnpike
    {m : ℕ} (T : Set ((Fin m → ℝ) × (Fin m → ℝ))) (hT : IsTechnology T)
    (xbar : Fin m → ℝ) (lam : ℝ) (pbar : Fin m → ℝ) (hray : IsVonNeumannRay T xbar lam pbar)
    (u : (Fin m → ℝ) → ℝ) (hu : Continuous u) (hu₀ : ∀ x, 0 ≤ x → 0 ≤ u x)
    (huhom : ∀ x (c : ℝ), 0 ≤ x → 0 ≤ c → u (c • x) = c * u x) (hux : 0 < u xbar)
    (K : ℝ) (hK : 0 < K) (huK : ∀ x, 0 ≤ x → u x ≤ K * stockValue pbar x)
    (x₀ : Fin m → ℝ) (hx₀ : ∃ (N₀ : ℕ) (x : ℕ → Fin m → ℝ) (γ : ℝ), 0 < γ ∧
      IsProgram T x₀ N₀ x ∧ x N₀ = γ • xbar) :
    (IsStrictRay T xbar lam pbar → TurnpikeProperty T u x₀ xbar) ∧
    (IsGeneralizedLeontief T → IsFacetStable (vonNeumannFacet T lam pbar) xbar →
      TurnpikeProperty T u x₀ xbar)

/-- Output under a plan `c`: `x₀` at date `0` and
`x_{t+1} = f(x_t - c_t, r_t)` on the shock history
(Brock–Mirman 1972, https://doi.org/10.1016/0022-0531(72)90135-4). -/
noncomputable def planOutput (f : ℝ → ℝ → ℝ) (x₀ : ℝ) (c : (t : ℕ) → (Fin t → ℝ) → ℝ) :
    (t : ℕ) → (Fin t → ℝ) → ℝ
  | 0, _ => x₀
  | t + 1, h => f (planOutput f x₀ c t (Fin.init h) - c t (Fin.init h)) (h (Fin.last t))

/-- Feasible plans: `c_t` is a measurable function of past shocks in `[a, b]` with
`0 ≤ c_t ≤ x_t` on every shock history in `[a, b]`
(Brock–Mirman 1972, https://doi.org/10.1016/0022-0531(72)90135-4). -/
def IsFeasiblePlan (a b : ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ) (c : (t : ℕ) → (Fin t → ℝ) → ℝ) :
    Prop :=
  ∀ t, Measurable (fun r : Fin t → Set.Icc a b => c t (fun i => (r i).1)) ∧
    ∀ h : Fin t → ℝ, (∀ i, h i ∈ Set.Icc a b) →
      0 ≤ c t h ∧ c t h ≤ planOutput f x₀ c t h

/-- Expected discounted utility `∑ β^t E[u(c_t)]` under iid shocks with law `ν`
(Brock–Mirman 1972, https://doi.org/10.1016/0022-0531(72)90135-4). -/
noncomputable def expectedUtility (u : ℝ → ℝ) (β : ℝ) (ν : Measure ℝ) [SigmaFinite ν]
    (c : (t : ℕ) → (Fin t → ℝ) → ℝ) : ℝ :=
  ∑' t, β ^ t * ∫ h, u (c t h) ∂(Measure.pi fun _ : Fin t => ν)

/-- Optimal plans: feasible and maximizing expected discounted utility
(Brock–Mirman 1972, https://doi.org/10.1016/0022-0531(72)90135-4). -/
def IsOptimalPlan (u : ℝ → ℝ) (β : ℝ) (ν : Measure ℝ) [SigmaFinite ν] (a b : ℝ)
    (f : ℝ → ℝ → ℝ) (x₀ : ℝ) (c : (t : ℕ) → (Fin t → ℝ) → ℝ) : Prop :=
  IsFeasiblePlan a b f x₀ c ∧
    ∀ c', IsFeasiblePlan a b f x₀ c' → expectedUtility u β ν c' ≤ expectedUtility u β ν c

/-- Output under the stationary policy `g`: `x_{t+1} = f(x_t - g(x_t), r_t)`
(Brock–Mirman 1972, https://doi.org/10.1016/0022-0531(72)90135-4). -/
noncomputable def policyOutput (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (x₀ : ℝ) :
    (t : ℕ) → (Fin t → ℝ) → ℝ
  | 0, _ => x₀
  | t + 1, h => f (policyOutput f g x₀ t (Fin.init h) -
      g (policyOutput f g x₀ t (Fin.init h))) (h (Fin.last t))

/-- The plan generated by the stationary policy `g`: `c_t = g(x_t)`
(Brock–Mirman 1972, https://doi.org/10.1016/0022-0531(72)90135-4). -/
noncomputable def stationaryPlan (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (x₀ : ℝ) :
    (t : ℕ) → (Fin t → ℝ) → ℝ :=
  fun t h => g (policyOutput f g x₀ t h)

/-- `π` is stationary for `x' = f(x - g(x), r)`: `π(S) = ∫ ν{r | f(x - g x, r) ∈ S} dπ(x)`
(Stokey–Lucas–Prescott 1989, https://doi.org/10.2307/j.ctvjnrt76). -/
def IsStationaryLaw (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (ν law : Measure ℝ) : Prop :=
  ∀ S, MeasurableSet S → law S = ∫⁻ x, ν {r | f (x - g x) r ∈ S} ∂law

/-- **Brock–Mirman stochastic optimal growth theorem.** Under the model assumptions
(iid shocks on `[a, b] ⊂ (0, ∞)` with `a, b` in the support, bounded strictly concave `u`
with `u'(0+) = ∞`, `f` jointly continuous, nondecreasing in the shock, strictly concave
with Inada conditions): (1) there is a continuous policy `g` with `0 < g(x) < x`, `g` and
`x - g(x)` strictly increasing, whose plan is optimal and a.e. the unique optimal plan;
(2) the Euler equation `u'(g x) = β E[u'(g(f(x - g x, r))) f_k(x - g x, r)]` holds; (3)
under strict crossing of `h_a, h_b` or the monotone mixing condition, the law of `x_t`
converges weakly, from every `x₀ > 0`, to the unique stationary law on `(0, ∞)`.

Sources: W. A. Brock and L. J. Mirman, Journal of Economic Theory 4(3) (1972), 479–513,
https://doi.org/10.1016/0022-0531(72)90135-4; N. L. Stokey, R. E. Lucas, Jr., and
E. C. Prescott, Recursive Methods in Economic Dynamics (1989),
https://doi.org/10.2307/j.ctvjnrt76. -/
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
