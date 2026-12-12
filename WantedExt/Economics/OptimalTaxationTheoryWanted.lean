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
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Wanted: optimal taxation theory

Ramsey's inverse elasticity rule, Diamond–Mirrlees production efficiency, Mirrlees's
optimal nonlinear income tax, Atkinson–Stiglitz uniform commodity taxation (Laroque's
domination form) and the Chamley–Judd zero long-run capital income tax.
-/

@[expose] public section

namespace WantedExt.Economics.OptimalTaxationTheoryWanted

open MeasureTheory Filter

/-- The value `∑ i, a i * b i` of the bundle `b` at the price vector `a`
(Auerbach 1985, https://doi.org/10.1016/s1573-4420(85)80005-7). -/
noncomputable def bundleValue {m : ℕ} (a b : Fin m → ℝ) : ℝ :=
  ∑ i, a i * b i

/-- Partial derivative in the first argument: `∂F/∂a (a, b)`
(Mirrlees 1971, https://doi.org/10.2307/2296779). -/
noncomputable def partialFst (F : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  deriv (fun a' => F a' b) a

/-- Partial derivative in the second argument: `∂F/∂b (a, b)`
(Mirrlees 1971, https://doi.org/10.2307/2296779). -/
noncomputable def partialSnd (F : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  deriv (fun b' => F a b') b

/-- Ramsey consumer surplus `S(q) = ∑ i, (u_i(x_i(q_i)) - q_i x_i(q_i))`
(Ramsey 1927, https://doi.org/10.2307/2222721). -/
noncomputable def consumerSurplus {m : ℕ} (u x : Fin m → ℝ → ℝ) (q : Fin m → ℝ) : ℝ :=
  ∑ i, (u i (x i (q i)) - q i * x i (q i))

/-- Commodity-tax revenue `R(t) = ∑ i, t_i x_i(p_i + t_i)`
(Ramsey 1927, https://doi.org/10.2307/2222721). -/
noncomputable def commodityTaxRevenue {m : ℕ} (x : Fin m → ℝ → ℝ) (p t : Fin m → ℝ) : ℝ :=
  ∑ i, t i * x i (p i + t i)

/-- Price elasticity of demand `ε(q) = -q x'(q) / x(q)`
(Ramsey 1927, https://doi.org/10.2307/2222721). -/
noncomputable def priceElasticity (x : ℝ → ℝ) (q : ℝ) : ℝ :=
  -(q * deriv x q) / x q

/-- Diamond–Mirrlees social welfare `Φ(q) = W(V¹(q), …, V^H(q))`
(Auerbach 1985, https://doi.org/10.1016/s1573-4420(85)80005-7). -/
noncomputable def socialWelfare {m H : ℕ} (W : (Fin H → ℝ) → ℝ)
    (V : Fin H → (Fin m → ℝ) → ℝ) (q : Fin m → ℝ) : ℝ :=
  W fun h => V h q

/-- **Ramsey's optimal commodity taxation rule** (quasi-linear, additively separable
utility, constant producer prices `p i > 0`). Demand `x i` satisfies
`u_i'(x_i(q)) = q` with `x_i(q) > 0` and `x_i` differentiable on the open set `O i` of
positive consumer prices. If `t*` maximizes `S(p + t)` among taxes with `p + t ∈ ∏ O i`
and revenue `R(t) ≥ R̄ > 0`, then there is `θ ∈ (0, 1]` with
`t*_i / (p_i + t*_i) = θ / ε_i` for every good `i`.

Sources: F. P. Ramsey, The Economic Journal 37(145) (1927), 47–61,
https://doi.org/10.2307/2222721; A. J. Auerbach, Handbook of Public Economics 1 (1985),
Ch. 2, https://doi.org/10.1016/s1573-4420(85)80005-7. -/
public theorem_wanted ramsey_inverse_elasticity_rule
    {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 < p i)
    (u : Fin m → ℝ → ℝ) (hu : ∀ i, ContDiffOn ℝ 2 (u i) (Set.Ioi 0))
    (hu₂ : ∀ i, ∀ y, 0 < y → deriv (deriv (u i)) y < 0)
    (x : Fin m → ℝ → ℝ) (O : Fin m → Set ℝ) (hO : ∀ i, IsOpen (O i))
    (hOpos : ∀ i, O i ⊆ Set.Ioi 0)
    (hx : ∀ i, ∀ q ∈ O i,
      0 < x i q ∧ DifferentiableAt ℝ (x i) q ∧ deriv (u i) (x i q) = q)
    (Rbar : ℝ) (hRbar : 0 < Rbar) (tStar : Fin m → ℝ)
    (hmem : ∀ i, p i + tStar i ∈ O i)
    (hfeas : Rbar ≤ commodityTaxRevenue x p tStar)
    (hopt : ∀ t : Fin m → ℝ, (∀ i, p i + t i ∈ O i) →
      Rbar ≤ commodityTaxRevenue x p t →
      consumerSurplus u x (p + t) ≤ consumerSurplus u x (p + tStar)) :
    ∃ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ i,
      tStar i / (p i + tStar i) = θ / priceElasticity (x i) (p i + tStar i)

/-- **Diamond–Mirrlees production efficiency theorem.** Let `q*` maximize
`Φ(q) = W(V¹(q), …, V^H(q))` subject to `X(q) ∈ Y`, with `X` continuous, `W` strictly
increasing and each `V^h` continuous, and suppose lowering `q_k` slightly below `q*_k`
strictly raises `Φ`. Then `X(q*)` lies on the frontier of `Y`; if `Y` is convex there is
a nonzero `π` with `π · y ≤ π · X(q*)` on `Y`; and for any such `π`, if
`Y = Y_pub + Y_priv` with `Y_priv` a convex cone and `X(q*) = y_pub + y_priv`, then
`y_pub` maximizes `π · y` on `Y_pub`, `y_priv` maximizes it on `Y_priv`, and
`π · y_priv = 0`; so public and private producers face common producer prices
proportional to `π`: for nonzero `π`, every positive multiple of `π` supports both `Y_pub`
and the cone `Y_priv` with zero private profit, so public and private producers share
marginal rates of transformation.

Sources: P. A. Diamond and J. A. Mirrlees, American Economic Review 61(1) (1971), 8–27;
A. J. Auerbach, Handbook of Public Economics 1 (1985), Ch. 2,
https://doi.org/10.1016/s1573-4420(85)80005-7. -/
public theorem_wanted diamond_mirrlees_production_efficiency
    {m H : ℕ} (W : (Fin H → ℝ) → ℝ) (hW : StrictMono W)
    (V : Fin H → (Fin m → ℝ) → ℝ) (hV : ∀ h, Continuous (V h))
    (X : (Fin m → ℝ) → Fin m → ℝ) (hX : Continuous X)
    (Y : Set (Fin m → ℝ)) (qStar : Fin m → ℝ) (hfeas : X qStar ∈ Y)
    (hopt : ∀ q, X q ∈ Y → socialWelfare W V q ≤ socialWelfare W V qStar)
    (k : Fin m) (hk : ∃ δ > 0, ∀ s ∈ Set.Ioo (0 : ℝ) δ,
      socialWelfare W V qStar <
        socialWelfare W V (Function.update qStar k (qStar k - s))) :
    X qStar ∈ frontier Y ∧
    (Convex ℝ Y → ∃ sp : Fin m → ℝ, sp ≠ 0 ∧
      ∀ y ∈ Y, bundleValue sp y ≤ bundleValue sp (X qStar)) ∧
    ∀ sp : Fin m → ℝ, sp ≠ 0 → (∀ y ∈ Y, bundleValue sp y ≤ bundleValue sp (X qStar)) →
      ∀ (Ypub Ypriv : Set (Fin m → ℝ)) (ypub ypriv : Fin m → ℝ),
      (∀ y, y ∈ Y ↔ ∃ a ∈ Ypub, ∃ b ∈ Ypriv, y = a + b) →
      Convex ℝ Ypriv → (∀ y ∈ Ypriv, ∀ c : ℝ, 0 ≤ c → c • y ∈ Ypriv) →
      ypub ∈ Ypub → ypriv ∈ Ypriv → X qStar = ypub + ypriv →
      (∀ y ∈ Ypub, bundleValue sp y ≤ bundleValue sp ypub) ∧
      (∀ y ∈ Ypriv, bundleValue sp y ≤ bundleValue sp ypriv) ∧
      bundleValue sp ypriv = 0 ∧
      ∀ c : ℝ, 0 < c → c • sp ≠ 0 ∧
        (∀ y ∈ Ypub, bundleValue (c • sp) y ≤ bundleValue (c • sp) ypub) ∧
        (∀ y ∈ Ypriv, bundleValue (c • sp) y ≤ bundleValue (c • sp) ypriv) ∧
        bundleValue (c • sp) ypriv = 0

/-- Incentive compatibility of `n ↦ (x(n), z(n))` on the skill set `N`:
`u(x(m), z(m)/n) ≤ u(x(n), z(n)/n)` for all `n, m ∈ N`
(Mirrlees 1971, https://doi.org/10.2307/2296779). -/
def IsIncentiveCompatible (u : ℝ → ℝ → ℝ) (N : Set ℝ) (x z : ℝ → ℝ) : Prop :=
  ∀ n ∈ N, ∀ m ∈ N, u (x m) (z m / n) ≤ u (x n) (z n / n)

/-- Local absolute continuity on `N`: on every `[c, d] ⊆ N`, for each `ε > 0` there is
`δ > 0` such that disjoint subintervals `(a_i, b_i)` of total length `< δ` satisfy
`∑ |U(b_i) - U(a_i)| < ε` (Mirrlees 1971, https://doi.org/10.2307/2296779). -/
def LocallyAbsolutelyContinuousOn (U : ℝ → ℝ) (N : Set ℝ) : Prop :=
  ∀ c d, Set.Icc c d ⊆ N → ∀ ε > 0, ∃ δ > 0, ∀ (k : ℕ) (a b : Fin k → ℝ),
    (∀ i, c ≤ a i ∧ a i ≤ b i ∧ b i ≤ d) →
    Pairwise (fun i j => Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) →
    ∑ i, (b i - a i) < δ → ∑ i, |U (b i) - U (a i)| < ε

/-- Slope `-u_y(x, z/n) / (n u_x(x, z/n))` of a type-`n` indifference curve in the
`(z, x)` plane (Mirrlees 1971, https://doi.org/10.2307/2296779). -/
noncomputable def earningsSlope (u : ℝ → ℝ → ℝ) (n z x : ℝ) : ℝ :=
  -partialSnd u x (z / n) / (n * partialFst u x (z / n))

/-- The schedule `T` implements `(x, z)` on `N`: `x(n) = z(n) - T(z(n))`, `z(n) ≥ 0`, and
`z(n)` maximizes `u(z' - T(z'), z'/n)` over `z' ≥ 0`
(Mirrlees 1971, https://doi.org/10.2307/2296779). -/
def ImplementsSchedule (u : ℝ → ℝ → ℝ) (T : ℝ → ℝ) (N : Set ℝ) (x z : ℝ → ℝ) : Prop :=
  ∀ n ∈ N, x n = z n - T (z n) ∧ 0 ≤ z n ∧
    ∀ z' : ℝ, 0 ≤ z' → u (z' - T z') (z' / n) ≤ u (x n) (z n / n)

/-- `(x, z)` solves the Mirrlees problem: it is incentive compatible with `z ≥ 0`,
meets `∫_N (z - x) f ≥ R̄`, and maximizes `∫_N G(u(x, z/n)) f` among such allocations
(integrands integrable) (Mirrlees 1971, https://doi.org/10.2307/2296779). -/
def IsOptimalIncomeTaxAllocation (u : ℝ → ℝ → ℝ) (G f : ℝ → ℝ) (N : Set ℝ) (Rbar : ℝ)
    (x z : ℝ → ℝ) : Prop :=
  let adm : (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun x' z' =>
    IsIncentiveCompatible u N x' z' ∧ (∀ n ∈ N, 0 ≤ z' n) ∧
    Integrable (fun n => G (u (x' n) (z' n / n)) * f n) ((volume : Measure ℝ).restrict N) ∧
    Integrable (fun n => (z' n - x' n) * f n) ((volume : Measure ℝ).restrict N) ∧
    Rbar ≤ ∫ n in N, (z' n - x' n) * f n
  adm x z ∧ ∀ x' z', adm x' z' →
    ∫ n in N, G (u (x' n) (z' n / n)) * f n ≤ ∫ n in N, G (u (x n) (z n / n)) * f n

/-- **Mirrlees's optimal nonlinear income taxation theorem.** With `u` twice continuously
differentiable, `u_x > 0`, `u_y < 0`, concave, consumption normal (the marginal rate
`-u_y/u_x` nondecreasing in labor) and single crossing (`earningsSlope` strictly
decreasing in skill): (1) every incentive-compatible allocation with `z ≥ 0`
has `z` nondecreasing,
`U(n) = u(x(n), z(n)/n)` locally absolutely continuous on `N`, and
`U'(n) = -(z(n)/n²) u_y(x(n), z(n)/n)` for almost every `n ∈ N`; (2) if `T` implements
an optimal allocation and is differentiable at an earnings level `z > 0` chosen by some
type, then `0 ≤ T'(z) ≤ 1` for almost every such
type. Utility is given on all of `ℝ²`.

Source: J. A. Mirrlees, The Review of Economic Studies 38(2) (1971), 175–208,
https://doi.org/10.2307/2296779. -/
public theorem_wanted mirrlees_optimal_nonlinear_income_tax
    (N : Set ℝ) (hN : N.OrdConnected) (hNpos : N ⊆ Set.Ioi 0)
    (hNint : (interior N).Nonempty)
    (u : ℝ → ℝ → ℝ) (hu : ContDiff ℝ 2 (fun v : ℝ × ℝ => u v.1 v.2))
    (hux : ∀ a b, 0 < partialFst u a b) (huy : ∀ a b, partialSnd u a b < 0)
    (hconc : ConcaveOn ℝ Set.univ (fun v : ℝ × ℝ => u v.1 v.2))
    (hnormal : ∀ a, Monotone (fun b => -partialSnd u a b / partialFst u a b))
    (hsc : ∀ z a, 0 ≤ z → StrictAntiOn (fun n => earningsSlope u n z a) N) :
    (∀ x z : ℝ → ℝ, IsIncentiveCompatible u N x z → (∀ n ∈ N, 0 ≤ z n) →
      MonotoneOn z N ∧
      LocallyAbsolutelyContinuousOn (fun n => u (x n) (z n / n)) N ∧
      ∀ᵐ n ∂((volume : Measure ℝ).restrict N),
        HasDerivAt (fun n' => u (x n') (z n' / n'))
          (-(z n / n ^ 2) * partialSnd u (x n) (z n / n)) n) ∧
    ∀ (G f : ℝ → ℝ) (Rbar : ℝ) (T x z : ℝ → ℝ), StrictMono G →
      ConcaveOn ℝ Set.univ G → (∀ n ∈ N, 0 < f n) → ContinuousOn f N →
      IsOptimalIncomeTaxAllocation u G f N Rbar x z → ImplementsSchedule u T N x z →
      ∀ᵐ n ∂((volume : Measure ℝ).restrict N), 0 < z n → DifferentiableAt ℝ T (z n) →
        0 ≤ deriv T (z n) ∧ deriv T (z n) ≤ 1

/-- Budget set of the Atkinson–Stiglitz economy: `x ≥ 0`, `z ≥ 0` and
`(p + t) · x ≤ z - T(z)` (Laroque 2005, https://doi.org/10.1016/j.econlet.2004.10.010). -/
def InBudget {m : ℕ} (p t : Fin m → ℝ) (T : ℝ → ℝ) (x : Fin m → ℝ) (z : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ z ∧ bundleValue (p + t) x ≤ z - T z

/-- `(T, t)` with choices `(x, z)` is admissible: consumer prices `p + t ≫ 0`, every type
`n ∈ N` chooses optimally in
its budget, and revenue `∫_N (T(z) + t · x) f` is integrable and at least `R̄`
(Laroque 2005, https://doi.org/10.1016/j.econlet.2004.10.010). -/
def IsAdmissibleTaxPair {m : ℕ} (p : Fin m → ℝ) (g : (Fin m → ℝ) → ℝ) (uhat : ℝ → ℝ → ℝ)
    (N : Set ℝ) (fd : ℝ → ℝ) (Rbar : ℝ) (T : ℝ → ℝ) (t : Fin m → ℝ) (x : ℝ → Fin m → ℝ)
    (z : ℝ → ℝ) : Prop :=
  (∀ j, 0 < p j + t j) ∧
  (∀ n ∈ N, InBudget p t T (x n) (z n) ∧ ∀ x' z', InBudget p t T x' z' →
    uhat (g x') (z' / n) ≤ uhat (g (x n)) (z n / n)) ∧
  Integrable (fun n => (T (z n) + bundleValue t (x n)) * fd n)
    ((volume : Measure ℝ).restrict N) ∧
  Rbar ≤ ∫ n in N, (T (z n) + bundleValue t (x n)) * fd n

/-- `(T, t, x, z)` is optimal for the welfare functional `Wf` of utility profiles on `N`:
admissible, and no admissible pair gives a higher `Wf`
(Laroque 2005, https://doi.org/10.1016/j.econlet.2004.10.010). -/
def IsWelfareOptimal {m : ℕ} (p : Fin m → ℝ) (g : (Fin m → ℝ) → ℝ) (uhat : ℝ → ℝ → ℝ)
    (N : Set ℝ) (fd : ℝ → ℝ) (Rbar : ℝ) (Wf : (ℝ → ℝ) → ℝ) (T : ℝ → ℝ) (t : Fin m → ℝ)
    (x : ℝ → Fin m → ℝ) (z : ℝ → ℝ) : Prop :=
  IsAdmissibleTaxPair p g uhat N fd Rbar T t x z ∧
  ∀ (T' : ℝ → ℝ) (t' : Fin m → ℝ) (x' : ℝ → Fin m → ℝ) (z' : ℝ → ℝ),
    IsAdmissibleTaxPair p g uhat N fd Rbar T' t' x' z' →
    Wf (N.indicator fun n => uhat (g (x' n)) (z' n / n)) ≤
      Wf (N.indicator fun n => uhat (g (x n)) (z n / n))

/-- **Atkinson–Stiglitz uniform commodity taxation theorem** (Laroque's domination
form). With `u(x, y) = û(g(x), y)`, `g` continuous and locally nonsatiated, `û` strictly
increasing in its first argument, producer prices `p ≫ 0`, and a pair `(T, t)` with
`p + t ≫ 0` under which every type `n ∈ N` has an optimal choice `(x(n), z(n))`, there is
an income tax `T̃` such that, with `t = 0`, every type attains its old utility at its old
earnings, keeping those earnings is optimal, and the revenue `T̃(z(n))` collected from
it is at least `T(z(n)) + t · x(n)`; integrating, aggregate revenue does not fall, so
`(T̃, 0)` meets any revenue requirement `(T, t)` meets with the same utilities: if the
joint problem has an optimum, it has one with `t = 0` (scope: measurable choices whose
earnings `z f` and producer cost `(p · x) f` are integrable on `N`, i.e. finite first
moments under the skill density; other cases are not covered).

Sources: A. B. Atkinson and J. E. Stiglitz, Journal of Public Economics 6(1–2) (1976),
55–75, https://doi.org/10.1016/0047-2727(76)90041-4; G. Laroque, Economics Letters 87(1)
(2005), 141–144, https://doi.org/10.1016/j.econlet.2004.10.010. -/
public theorem_wanted atkinson_stiglitz_laroque_domination
    {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 < p i)
    (g : (Fin m → ℝ) → ℝ) (hg : Continuous g)
    (hlns : ∀ x, 0 ≤ x → ∀ ε > 0, ∃ x', 0 ≤ x' ∧ ‖x' - x‖ < ε ∧ g x < g x')
    (uhat : ℝ → ℝ → ℝ) (huhat : ∀ y, StrictMono (fun a => uhat a y))
    (N : Set ℝ) (hN : N ⊆ Set.Ioi 0) (hNm : MeasurableSet N)
    (fd : ℝ → ℝ) (hfd : ∀ n ∈ N, 0 ≤ fd n) (Rbar : ℝ)
    (T : ℝ → ℝ) (t : Fin m → ℝ)
    (xc : ℝ → Fin m → ℝ) (zc : ℝ → ℝ) (hxc : Measurable xc) (hzc : Measurable zc)
    (hadm : IsAdmissibleTaxPair p g uhat N fd Rbar T t xc zc)
    (hzi : Integrable (fun n => zc n * fd n) ((volume : Measure ℝ).restrict N))
    (hxi : Integrable (fun n => bundleValue p (xc n) * fd n)
      ((volume : Measure ℝ).restrict N)) :
    ∃ Ttil : ℝ → ℝ, (∀ n ∈ N,
      (∃ x, InBudget p 0 Ttil x (zc n) ∧
        uhat (g x) (zc n / n) = uhat (g (xc n)) (zc n / n)) ∧
      (∀ x z, InBudget p 0 Ttil x z → uhat (g x) (z / n) ≤ uhat (g (xc n)) (zc n / n)) ∧
      T (zc n) + bundleValue t (xc n) ≤ Ttil (zc n)) ∧
    Integrable (fun n => Ttil (zc n) * fd n) ((volume : Measure ℝ).restrict N) ∧
    (∫ n in N, (T (zc n) + bundleValue t (xc n)) * fd n) ≤
      (∫ n in N, Ttil (zc n) * fd n) ∧
    ∀ Wf : (ℝ → ℝ) → ℝ, IsWelfareOptimal p g uhat N fd Rbar Wf T t xc zc →
      ∃ xt : ℝ → Fin m → ℝ, IsWelfareOptimal p g uhat N fd Rbar Wf Ttil 0 xt zc

/-- Chamley's pseudo-utility `W(c, l) = U(c, l) + Φ (U_c c + U_l l)`
(Chamley 1986, https://doi.org/10.2307/1911310). -/
noncomputable def pseudoUtility (U : ℝ → ℝ → ℝ) (Φ : ℝ) (c l : ℝ) : ℝ :=
  U c l + Φ * (partialFst U c l * c + partialSnd U c l * l)

/-- Discounted welfare `∫_0^∞ e^{-ρ s} w(s) ds` of a flow `w`
(Chamley 1986, https://doi.org/10.2307/1911310). -/
noncomputable def discountedWelfare (ρ : ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ s in Set.Ici 0, Real.exp (-(ρ * s)) * w s

/-- A competitive equilibrium of Chamley's economy from `(k₀, b₀)`: for `s ≥ 0`, resource
constraint `k̇ = F(k, l) - c - g`, household Euler equation
`d/ds U_c = U_c (ρ - (1 - τ_k) F_k)`, labor condition `-U_l = U_c (1 - τ_l) F_l`,
household budget `ȧ = (1 - τ_k) F_k a + (1 - τ_l) F_l l - c` for assets `a = k + b`,
government budget `ḃ = (1 - τ_k) F_k b + g - τ_k F_k k - τ_l F_l l`, `τ_k ≤ τ̄`,
transversality `e^{-ρ s} U_c (k + b) → 0`, and household optimality: `(c, l)` maximizes
discounted utility among household paths `(c', l', a')` with `a'(0) = k₀ + b₀`, the budget
`ȧ' = (1 - τ_k) F_k a' + (1 - τ_l) F_l l' - c'` at equilibrium prices, and the no-Ponzi
condition `liminf e^{-ρ s} U_c a' ≥ 0`
(Chamley 1986, https://doi.org/10.2307/1911310). -/
def IsChamleyEquilibrium (ρ τbar k₀ b₀ : ℝ) (U F : ℝ → ℝ → ℝ) (g c l k τk τl bd : ℝ → ℝ) :
    Prop :=
  k 0 = k₀ ∧ bd 0 = b₀ ∧ (∀ s, 0 ≤ s →
    HasDerivAt k (F (k s) (l s) - c s - g s) s ∧
    HasDerivAt (fun r => partialFst U (c r) (l r))
      (partialFst U (c s) (l s) * (ρ - (1 - τk s) * partialFst F (k s) (l s))) s ∧
    -partialSnd U (c s) (l s) =
      partialFst U (c s) (l s) * ((1 - τl s) * partialSnd F (k s) (l s)) ∧
    HasDerivAt (fun r => k r + bd r)
      ((1 - τk s) * partialFst F (k s) (l s) * (k s + bd s) +
        (1 - τl s) * partialSnd F (k s) (l s) * l s - c s) s ∧
    HasDerivAt bd ((1 - τk s) * partialFst F (k s) (l s) * bd s + g s -
      τk s * partialFst F (k s) (l s) * k s - τl s * partialSnd F (k s) (l s) * l s) s ∧
    τk s ≤ τbar) ∧
  Tendsto (fun s => Real.exp (-(ρ * s)) * partialFst U (c s) (l s) * (k s + bd s)) atTop
    (nhds 0) ∧
  MeasureTheory.IntegrableOn (fun s => Real.exp (-(ρ * s)) * U (c s) (l s)) (Set.Ici 0) ∧
  ∀ c' l' a' : ℝ → ℝ, a' 0 = k₀ + b₀ →
    (∀ s, 0 ≤ s → 0 ≤ c' s ∧ 0 ≤ l' s ∧ HasDerivAt a'
      ((1 - τk s) * partialFst F (k s) (l s) * a' s +
        (1 - τl s) * partialSnd F (k s) (l s) * l' s - c' s) s) →
    (∀ ε > 0, ∀ᶠ s in atTop, -ε ≤ Real.exp (-(ρ * s)) * partialFst U (c s) (l s) * a' s) →
    MeasureTheory.IntegrableOn (fun s => Real.exp (-(ρ * s)) * U (c' s) (l' s)) (Set.Ici 0) →
    discountedWelfare ρ (fun s => U (c' s) (l' s)) ≤
      discountedWelfare ρ (fun s => U (c s) (l s))

/-- A Ramsey plan of Chamley's economy: an equilibrium whose integrable welfare
`∫_0^∞ e^{-ρ s} U(c, l) ds` is at least that of every equilibrium from `(k₀, b₀)` with
integrable welfare (Chamley 1986, https://doi.org/10.2307/1911310). -/
def IsChamleyRamseyPlan (ρ τbar k₀ b₀ : ℝ) (U F : ℝ → ℝ → ℝ) (g c l k τk τl bd : ℝ → ℝ) :
    Prop :=
  IsChamleyEquilibrium ρ τbar k₀ b₀ U F g c l k τk τl bd ∧
  MeasureTheory.IntegrableOn (fun s => Real.exp (-(ρ * s)) * U (c s) (l s)) (Set.Ici 0) ∧
  ∀ c' l' k' τk' τl' bd' : ℝ → ℝ,
    IsChamleyEquilibrium ρ τbar k₀ b₀ U F g c' l' k' τk' τl' bd' →
    MeasureTheory.IntegrableOn (fun s => Real.exp (-(ρ * s)) * U (c' s) (l' s)) (Set.Ici 0) →
    discountedWelfare ρ (fun s => U (c' s) (l' s)) ≤
      discountedWelfare ρ (fun s => U (c s) (l s))

/-- A competitive equilibrium of Judd's economy from `k₀`: for `s ≥ 0`, resource constraint
`k̇ = F(k, l) - c_K - c_W - g`, workers' consumption `c_W = (1 - τ_l) F_l l`, capitalists'
budget `k̇ = (1 - τ_k) F_k k - c_K`, capitalists' Euler equation
`d/ds u_K'(c_K) = u_K'(c_K) (ρ - (1 - τ_k) F_k)`, `τ_k ≤ τ̄`, transversality
`e^{-ρ s} u_K'(c_K) k → 0`, and capitalist optimality: `c_K` maximizes discounted utility
among nonnegative paths `(c_K', k')` with `k'(0) = k₀` and `k̇' = (1 - τ_k) F_k k' - c_K'`
at the equilibrium factor prices and tax path
(Judd 1985, https://doi.org/10.1016/0047-2727(85)90020-9). -/
def IsJuddEquilibrium (ρ τbar k₀ : ℝ) (uK : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (g cK cW l k τk τl : ℝ → ℝ) : Prop :=
  k 0 = k₀ ∧ (∀ s, 0 ≤ s →
    0 ≤ cK s ∧ 0 ≤ k s ∧
    HasDerivAt k (F (k s) (l s) - cK s - cW s - g s) s ∧
    cW s = (1 - τl s) * partialSnd F (k s) (l s) * l s ∧
    HasDerivAt k ((1 - τk s) * partialFst F (k s) (l s) * k s - cK s) s ∧
    HasDerivAt (fun r => deriv uK (cK r))
      (deriv uK (cK s) * (ρ - (1 - τk s) * partialFst F (k s) (l s))) s ∧
    τk s ≤ τbar) ∧
  Tendsto (fun s => Real.exp (-(ρ * s)) * deriv uK (cK s) * k s) atTop (nhds 0) ∧
  MeasureTheory.IntegrableOn (fun s => Real.exp (-(ρ * s)) * uK (cK s)) (Set.Ici 0) ∧
  ∀ cK' k' : ℝ → ℝ, k' 0 = k₀ →
    (∀ s, 0 ≤ s → 0 ≤ cK' s ∧ 0 ≤ k' s ∧
      HasDerivAt k' ((1 - τk s) * partialFst F (k s) (l s) * k' s - cK' s) s) →
    MeasureTheory.IntegrableOn (fun s => Real.exp (-(ρ * s)) * uK (cK' s)) (Set.Ici 0) →
    discountedWelfare ρ (fun s => uK (cK' s)) ≤ discountedWelfare ρ (fun s => uK (cK s))

/-- A Ramsey plan of Judd's economy for weights `γ_K, γ_W`: an equilibrium maximizing the
integrable welfare `∫_0^∞ e^{-ρ s} (γ_K u_K(c_K) + γ_W u_W(c_W, l)) ds` over equilibria
from `k₀` (Judd 1985, https://doi.org/10.1016/0047-2727(85)90020-9). -/
def IsJuddRamseyPlan (ρ τbar k₀ γK γW : ℝ) (uK : ℝ → ℝ) (uW F : ℝ → ℝ → ℝ)
    (g cK cW l k τk τl : ℝ → ℝ) : Prop :=
  IsJuddEquilibrium ρ τbar k₀ uK F g cK cW l k τk τl ∧
  MeasureTheory.IntegrableOn
    (fun s => Real.exp (-(ρ * s)) * (γK * uK (cK s) + γW * uW (cW s) (l s)))
    (Set.Ici 0) ∧
  ∀ cK' cW' l' k' τk' τl' : ℝ → ℝ,
    IsJuddEquilibrium ρ τbar k₀ uK F g cK' cW' l' k' τk' τl' →
    MeasureTheory.IntegrableOn
    (fun s => Real.exp (-(ρ * s)) * (γK * uK (cK' s) + γW * uW (cW' s) (l' s)))
      (Set.Ici 0) →
    discountedWelfare ρ (fun s => γK * uK (cK' s) + γW * uW (cW' s) (l' s)) ≤
      discountedWelfare ρ (fun s => γK * uK (cK s) + γW * uW (cW s) (l s))

/-- **Chamley–Judd zero long-run capital income tax theorem.** (Chamley) Let
`(c, l, k, τ_k, τ_l, b)` be a Ramsey plan: a competitive equilibrium (household Euler
equation, labor condition, household and government budgets, `τ_k ≤ τ̄`) maximizing
discounted utility among all equilibria from `(k₀, b₀)`. Suppose its multipliers, the
capital costate `μ` and the implementability multiplier `Φ`, satisfy the planner's
conditions `μ̇ = μ (ρ - F_k)`, `W_c = μ`, `W_l = -μ F_l` from some date on, `W` the
pseudo-utility. The theorem is
conditional on convergence: if `c, l, k` converge to interior limits (with `ċ, l̇ → 0`),
`λ = U_c` converges to a positive limit and `μ` to a nonzero limit, then `τ_k → 0`.
(Judd) For any welfare
weights `γ_K, γ_W ≥ 0` (workers alone included), if a Ramsey plan of Judd's economy has
convergent multipliers `μ, ν` with `μ̇ = μ (ρ - F_k)` from some date on, `μ` has a nonzero
limit, `λ_K = u_K'(c_K)` has a positive limit and the allocation converges to an interior
steady state, then `τ_k → 0`. Straub
and Werning show the convergence hypotheses can fail.

Sources: K. L. Judd, Journal of Public Economics 28(1) (1985), 59–83,
https://doi.org/10.1016/0047-2727(85)90020-9; C. Chamley, Econometrica 54(3) (1986),
607–622, https://doi.org/10.2307/1911310; L. Straub and I. Werning, American Economic
Review 110(1) (2020), 86–119, https://doi.org/10.1257/aer.20150210. -/
public theorem_wanted chamley_judd_zero_capital_tax
    (ρ τbar gbar lbar k₀ b₀ : ℝ) (hρ : 0 < ρ) (hτbar : 0 < τbar) (hlbar : 0 < lbar)
    (U F : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (hU : ContDiffOn ℝ 2 (fun v : ℝ × ℝ => U v.1 v.2) (Set.Ioi 0 ×ˢ Set.Ioo 0 lbar))
    (hUc : ∀ a b, 0 < a → 0 < b → b < lbar → 0 < partialFst U a b)
    (hF : ContDiffOn ℝ 2 (fun v : ℝ × ℝ => F v.1 v.2) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hFk : ∀ a b, 0 < a → 0 < b → 0 < partialFst F a b)
    (hFcrs : ∀ a b r, 0 < a → 0 < b → 0 < r → F (r * a) (r * b) = r * F a b)
    (hg : Tendsto g atTop (nhds gbar)) :
    (∀ (c l k τk τl bd μ : ℝ → ℝ) (Φ cInf lInf kInf μInf lamInf : ℝ),
      IsChamleyRamseyPlan ρ τbar k₀ b₀ U F g c l k τk τl bd →
      (∀ᶠ s in atTop, HasDerivAt μ (μ s * (ρ - partialFst F (k s) (l s))) s ∧
        partialFst (pseudoUtility U Φ) (c s) (l s) = μ s ∧
        partialSnd (pseudoUtility U Φ) (c s) (l s) = -(μ s * partialSnd F (k s) (l s))) →
      Tendsto c atTop (nhds cInf) → Tendsto l atTop (nhds lInf) →
      Tendsto k atTop (nhds kInf) → Tendsto μ atTop (nhds μInf) → μInf ≠ 0 →
      Tendsto (fun s => partialFst U (c s) (l s)) atTop (nhds lamInf) → 0 < lamInf →
      0 < cInf → 0 < lInf → lInf < lbar → 0 < kInf →
      (∀ᶠ s in atTop, DifferentiableAt ℝ c s ∧ DifferentiableAt ℝ l s) →
      Tendsto (deriv c) atTop (nhds 0) → Tendsto (deriv l) atTop (nhds 0) →
      Tendsto τk atTop (nhds 0)) ∧
    ∀ (uK : ℝ → ℝ) (uW : ℝ → ℝ → ℝ) (γK γW : ℝ) (cK cW l k τk τl μ ν : ℝ → ℝ)
      (cInf lInf kInf μInf νInf lamInf : ℝ),
      ContDiffOn ℝ 2 uK (Set.Ioi 0) → (∀ a, 0 < a → 0 < deriv uK a) →
      0 ≤ γK → 0 ≤ γW → 0 < γK + γW →
      IsJuddRamseyPlan ρ τbar k₀ γK γW uK uW F g cK cW l k τk τl →
      (∀ᶠ s in atTop, HasDerivAt μ (μ s * (ρ - partialFst F (k s) (l s))) s) →
      Tendsto cK atTop (nhds cInf) → Tendsto l atTop (nhds lInf) →
      Tendsto k atTop (nhds kInf) → Tendsto μ atTop (nhds μInf) →
      Tendsto ν atTop (nhds νInf) → μInf ≠ 0 →
      Tendsto (fun s => deriv uK (cK s)) atTop (nhds lamInf) → 0 < lamInf →
      0 < cInf → 0 < lInf → 0 < kInf →
      (∀ᶠ s in atTop, DifferentiableAt ℝ cK s) → Tendsto (deriv cK) atTop (nhds 0) →
      Tendsto τk atTop (nhds 0)

end WantedExt.Economics.OptimalTaxationTheoryWanted
