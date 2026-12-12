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
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Integrability of demand and Gorman aggregation

Statements of the Hurwicz–Uzawa integrability theorem and of Gorman's polar form exact linear
aggregation theorem, with the demand-function and Slutsky-matrix vocabulary they use.
Commodity bundles and prices are vectors `Fin n → ℝ`; a demand function is a curried map
`h : (Fin n → ℝ) → ℝ → Fin n → ℝ`, read only on `Ω = ℝⁿ₊₊ × ℝ₊₊`.
-/

@[expose] public section

namespace WantedExt.Economics.IntegrabilityAggregationWanted

/-- The nonnegative orthant `ℝⁿ₊ = {x | ∀ i, 0 ≤ x i}` of commodity bundles.

Source: L. Hurwicz and H. Uzawa, On the integrability of demand functions (1971),
[doi:10.1017/cbo9780511664496.004](https://doi.org/10.1017/cbo9780511664496.004). -/
def nonnegOrthant (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- The strictly positive orthant `ℝⁿ₊₊ = {p | ∀ i, 0 < p i}` of prices.

Source: L. Hurwicz and H. Uzawa (1971),
[doi:10.1017/cbo9780511664496.004](https://doi.org/10.1017/cbo9780511664496.004). -/
def positiveOrthant (n : ℕ) : Set (Fin n → ℝ) := {p | ∀ i, 0 < p i}

/-- The price–income domain `Ω = ℝⁿ₊₊ × ℝ₊₊ = {(p, m) | p ∈ ℝⁿ₊₊, 0 < m}`.

Source: L. Hurwicz and H. Uzawa (1971),
[doi:10.1017/cbo9780511664496.004](https://doi.org/10.1017/cbo9780511664496.004). -/
def priceIncomeDomain (n : ℕ) : Set ((Fin n → ℝ) × ℝ) :=
  {q | q.1 ∈ positiveOrthant n ∧ 0 < q.2}

/-- The budget set `B(p, m) = {x ∈ ℝⁿ₊ | ∑ i, p i * x i ≤ m}`.

Source: L. Hurwicz and H. Uzawa (1971),
[doi:10.1017/cbo9780511664496.004](https://doi.org/10.1017/cbo9780511664496.004). -/
def budgetSet {n : ℕ} (p : Fin n → ℝ) (m : ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ nonnegOrthant n ∧ ∑ i, p i * x i ≤ m}

/-- Budget balance (Walras' law): `∑ i, p i * h p m i = m` for every `(p, m) ∈ Ω`.

Source: L. Hurwicz and H. Uzawa (1971),
[doi:10.1017/cbo9780511664496.004](https://doi.org/10.1017/cbo9780511664496.004). -/
def SatisfiesBudgetBalance {n : ℕ} (h : (Fin n → ℝ) → ℝ → Fin n → ℝ) : Prop :=
  ∀ p m, (p, m) ∈ priceIncomeDomain n → ∑ i, p i * h p m i = m

/-- Homogeneity of degree zero: `h (c • p) (c * m) = h p m` for every `(p, m) ∈ Ω` and
every `c > 0`.

Source: L. Hurwicz and H. Uzawa (1971),
[doi:10.1017/cbo9780511664496.004](https://doi.org/10.1017/cbo9780511664496.004). -/
def IsHomogeneousOfDegreeZero {n : ℕ} (h : (Fin n → ℝ) → ℝ → Fin n → ℝ) : Prop :=
  ∀ p m, (p, m) ∈ priceIncomeDomain n → ∀ c : ℝ, 0 < c →
    h (fun i => c * p i) (c * m) = h p m

/-- `h` is rationalized by the utility function `u`: for every `(p, m) ∈ Ω`, the bundle
`h p m` is the unique maximizer of `u` over `B(p, m)`, that is, `h p m ∈ B(p, m)` and
`u x < u (h p m)` for every other `x ∈ B(p, m)`.

Source: L. Hurwicz and H. Uzawa (1971),
[doi:10.1017/cbo9780511664496.004](https://doi.org/10.1017/cbo9780511664496.004). -/
def IsRationalizedBy {n : ℕ} (h : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (u : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ p m, (p, m) ∈ priceIncomeDomain n →
    h p m ∈ budgetSet p m ∧ ∀ x ∈ budgetSet p m, x ≠ h p m → u x < u (h p m)

/-- The price partial derivative `∂hᵢ/∂pⱼ (p, m)`: the derivative at `t = p j` of
`t ↦ hᵢ (Function.update p j t) m`.

Source: L. Hurwicz and H. Uzawa (1971),
[doi:10.1017/cbo9780511664496.004](https://doi.org/10.1017/cbo9780511664496.004). -/
noncomputable def priceDeriv {n : ℕ} (h : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (p : Fin n → ℝ) (m : ℝ) (i j : Fin n) : ℝ :=
  deriv (fun t => h (Function.update p j t) m i) (p j)

/-- The income partial derivative `∂hᵢ/∂m (p, m)`: the derivative at `m` of `t ↦ hᵢ p t`.

Source: L. Hurwicz and H. Uzawa (1971),
[doi:10.1017/cbo9780511664496.004](https://doi.org/10.1017/cbo9780511664496.004). -/
noncomputable def incomeDeriv {n : ℕ} (h : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (p : Fin n → ℝ) (m : ℝ) (i : Fin n) : ℝ :=
  deriv (fun t => h p t i) m

/-- The Slutsky matrix entry
`S i j (p, m) = ∂hᵢ/∂pⱼ (p, m) + hⱼ (p, m) * ∂hᵢ/∂m (p, m)`.

Source: L. Hurwicz and H. Uzawa (1971),
[doi:10.1017/cbo9780511664496.004](https://doi.org/10.1017/cbo9780511664496.004). -/
noncomputable def slutskyEntry {n : ℕ} (h : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (p : Fin n → ℝ) (m : ℝ) (i j : Fin n) : ℝ :=
  priceDeriv h p m i j + h p m j * incomeDeriv h p m i

/-- **Hurwicz–Uzawa integrability theorem.** Let `n ≥ 2` and let `h : Ω → ℝⁿ₊` be a
continuously differentiable demand function with budget balance `p · h(p, m) = m`,
homogeneity of degree zero, symmetric Slutsky matrix `S i j = S j i`, negative semidefinite
Slutsky matrix `∑ i, ∑ j, v i * S i j * v j ≤ 0`, and bounded income effects: every
`p̄ ∈ ℝⁿ₊₊` has a neighborhood `U` and a constant `M` with `|∂hᵢ/∂m (p, m)| ≤ M` for all
`i`, all `p ∈ U` and all `m > 0`. Then some upper semicontinuous, nondecreasing,
quasiconcave utility `u` on `ℝⁿ₊` rationalizes `h`: for every `(p, m) ∈ Ω`, `h(p, m)` is the
unique maximizer of `u` over `B(p, m)`.

Source: L. Hurwicz and H. Uzawa, On the integrability of demand functions, in Preferences,
Utility, and Demand (1971), pp. 114–148,
[doi:10.1017/cbo9780511664496.004](https://doi.org/10.1017/cbo9780511664496.004). -/
theorem_wanted hurwicz_uzawa_integrability {n : ℕ} (hn : 2 ≤ n)
    (h : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (h_nonneg : ∀ p m, (p, m) ∈ priceIncomeDomain n → ∀ i, 0 ≤ h p m i)
    (h_C1 : ContDiffOn ℝ 1 (fun q : (Fin n → ℝ) × ℝ => h q.1 q.2)
      (priceIncomeDomain n))
    (h_budget : SatisfiesBudgetBalance h)
    (h_hom : IsHomogeneousOfDegreeZero h)
    (h_symm : ∀ p m, (p, m) ∈ priceIncomeDomain n → ∀ i j,
      slutskyEntry h p m i j = slutskyEntry h p m j i)
    (h_nsd : ∀ p m, (p, m) ∈ priceIncomeDomain n → ∀ v : Fin n → ℝ,
      ∑ i, ∑ j, v i * slutskyEntry h p m i j * v j ≤ 0)
    (h_income : ∀ pbar ∈ positiveOrthant n, ∃ U ∈ nhds pbar, ∃ M : ℝ,
      ∀ p ∈ U, ∀ m : ℝ, 0 < m → ∀ i, |incomeDeriv h p m i| ≤ M) :
    ∃ u : (Fin n → ℝ) → ℝ, UpperSemicontinuousOn u (nonnegOrthant n) ∧
      MonotoneOn u (nonnegOrthant n) ∧ QuasiconcaveOn ℝ (nonnegOrthant n) u ∧
      IsRationalizedBy h u

/-- Local nonsatiation on `ℝⁿ₊`: for every `x ∈ ℝⁿ₊` and `ε > 0` there is `y ∈ ℝⁿ₊` with
`dist y x < ε` and `u x < u y`.

Source: W. M. Gorman, Community Preference Fields (1953),
[doi:10.2307/1906943](https://doi.org/10.2307/1906943). -/
def IsLocallyNonsatiated {n : ℕ} (u : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x ∈ nonnegOrthant n, ∀ ε : ℝ, 0 < ε →
    ∃ y ∈ nonnegOrthant n, dist y x < ε ∧ u x < u y

/-- The expenditure function `e(p, w) = inf {∑ i, p i * x i | x ∈ ℝⁿ₊, w ≤ u x}`, a minimum
when `u` is continuous, `p ∈ ℝⁿ₊₊` and the level `w` is attained.

Source: W. M. Gorman, On a Class of Preference Fields (1961),
[doi:10.1111/j.1467-999x.1961.tb00819.x](https://doi.org/10.1111/j.1467-999x.1961.tb00819.x).
-/
noncomputable def expenditure {n : ℕ} (u : (Fin n → ℝ) → ℝ) (p : Fin n → ℝ) (w : ℝ) : ℝ :=
  sInf ((fun x => ∑ i, p i * x i) '' {x | x ∈ nonnegOrthant n ∧ w ≤ u x})

/-- The price–wealth region of one consumer with utility `u`, demand `x` and income interval
`J`: `R = {(p, m) ∈ ℝⁿ₊₊ × J | ∀ p' ∈ ℝⁿ₊₊, e(p', u (x p m)) ∈ J}`, where
`u (x p m) = v(p, m)` is the indirect utility.

Source: W. M. Gorman (1961),
[doi:10.1111/j.1467-999x.1961.tb00819.x](https://doi.org/10.1111/j.1467-999x.1961.tb00819.x).
-/
def gormanRegion {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (J : Set ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  {q | q.1 ∈ positiveOrthant n ∧ q.2 ∈ J ∧
    ∀ p' ∈ positiveOrthant n, expenditure u p' (u (x q.1 q.2)) ∈ J}

/-- Positive homogeneity of degree one on `ℝⁿ₊₊`: `f (c • p) = c * f p` for every
`p ∈ ℝⁿ₊₊` and `c > 0`.

Source: W. M. Gorman (1961),
[doi:10.1111/j.1467-999x.1961.tb00819.x](https://doi.org/10.1111/j.1467-999x.1961.tb00819.x).
-/
def IsPosHomogeneousOfDegreeOne {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ p ∈ positiveOrthant n, ∀ c : ℝ, 0 < c → f (fun i => c * p i) = c * f p

/-- Exact aggregation: some `X` satisfies `∑ k, x k p (m k) = X p (∑ k, m k)` for every
`p ∈ ℝⁿ₊₊` and every income profile with `m k ∈ J k` for all `k`.

Source: W. M. Gorman, Community Preference Fields (1953),
[doi:10.2307/1906943](https://doi.org/10.2307/1906943). -/
def HasExactAggregation {n I : ℕ} (x : Fin I → (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (J : Fin I → Set ℝ) : Prop :=
  ∃ X : (Fin n → ℝ) → ℝ → Fin n → ℝ, ∀ p ∈ positiveOrthant n, ∀ ms : Fin I → ℝ,
    (∀ k, ms k ∈ J k) → ∑ k, x k p (ms k) = X p (∑ k, ms k)

/-- Parallel linear Engel curves: there are `a k` and a common `b` with
`x k p m = a k p + m • b p` for every `k`, every `p ∈ ℝⁿ₊₊` and every `m ∈ J k`.

Source: W. M. Gorman, Community Preference Fields (1953),
[doi:10.2307/1906943](https://doi.org/10.2307/1906943). -/
def HasParallelLinearEngelCurves {n I : ℕ} (x : Fin I → (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (J : Fin I → Set ℝ) : Prop :=
  ∃ a : Fin I → (Fin n → ℝ) → Fin n → ℝ, ∃ b : (Fin n → ℝ) → Fin n → ℝ,
    ∀ k, ∀ p ∈ positiveOrthant n, ∀ m ∈ J k, x k p m = a k p + m • b p

/-- Gorman polar form on regions `R k`: there are functions `α k` and a common `β > 0`,
differentiable and positively homogeneous of degree one on `ℝⁿ₊₊`, and functions `F k`,
strictly increasing and differentiable with `0 < deriv (F k)` on an open set `D k` containing
every argument below, such that `u k (x k p m) = F k ((m - α k p) / β p)` for every
`(p, m) ∈ R k`.

Source: W. M. Gorman, On a Class of Preference Fields (1961),
[doi:10.1111/j.1467-999x.1961.tb00819.x](https://doi.org/10.1111/j.1467-999x.1961.tb00819.x).
-/
def HasGormanPolarFormOn {n I : ℕ} (u : Fin I → (Fin n → ℝ) → ℝ)
    (x : Fin I → (Fin n → ℝ) → ℝ → Fin n → ℝ) (R : Fin I → Set ((Fin n → ℝ) × ℝ)) :
    Prop :=
  ∃ α : Fin I → (Fin n → ℝ) → ℝ, ∃ β : (Fin n → ℝ) → ℝ, ∃ F : Fin I → ℝ → ℝ,
    ∃ D : Fin I → Set ℝ,
    (∀ k, DifferentiableOn ℝ (α k) (positiveOrthant n) ∧
      IsPosHomogeneousOfDegreeOne (α k)) ∧
    DifferentiableOn ℝ β (positiveOrthant n) ∧ (∀ p ∈ positiveOrthant n, 0 < β p) ∧
    IsPosHomogeneousOfDegreeOne β ∧
    (∀ k, IsOpen (D k) ∧ StrictMonoOn (F k) (D k) ∧ DifferentiableOn ℝ (F k) (D k) ∧
      ∀ t ∈ D k, 0 < deriv (F k) t) ∧
    ∀ k, ∀ q ∈ R k, (q.2 - α k q.1) / β q.1 ∈ D k ∧
      u k (x k q.1 q.2) = F k ((q.2 - α k q.1) / β q.1)

/-- **Gorman's polar form exact linear aggregation theorem.** Let `I ≥ 2` consumers have
continuous, locally nonsatiated utilities `u k` on `ℝⁿ₊` whose unique maximizers `x k p m`
over `B(p, m)` are continuously differentiable demand functions on `Ω`. Let each `J k ⊆ ℝ₊₊`
be a nonempty open interval, and let each indirect utility `v k (p, m) = u k (x k p m)` be
differentiable on `ℝⁿ₊₊ × J k` with `∂v k/∂m > 0` there. Then exact aggregation holds if and
only if the Engel curves are parallel and linear, these imply the Gorman polar form
`v k (p, m) = F k ((m - α k p) / β p)` on the region `R k` (`gormanRegion`), and the polar
form on all of `ℝⁿ₊₊ × J k` implies parallel linear Engel curves. There are `n ≥ 2` goods.

Sources: W. M. Gorman, Community Preference Fields, Econometrica 21(1):63–80 (1953),
[doi:10.2307/1906943](https://doi.org/10.2307/1906943); W. M. Gorman, On a Class of
Preference Fields, Metroeconomica 13(2):53–56 (1961),
[doi:10.1111/j.1467-999x.1961.tb00819.x](https://doi.org/10.1111/j.1467-999x.1961.tb00819.x).
-/
theorem_wanted gorman_polar_form_aggregation {n I : ℕ} (hn : 2 ≤ n) (hI : 2 ≤ I)
    (u : Fin I → (Fin n → ℝ) → ℝ) (x : Fin I → (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (J : Fin I → Set ℝ)
    (hu_cont : ∀ k, ContinuousOn (u k) (nonnegOrthant n))
    (hu_lns : ∀ k, IsLocallyNonsatiated (u k))
    (hx_max : ∀ k, IsRationalizedBy (x k) (u k))
    (hx_C1 : ∀ k, ContDiffOn ℝ 1 (fun q : (Fin n → ℝ) × ℝ => x k q.1 q.2)
      (priceIncomeDomain n))
    (hJ : ∀ k, (J k).Nonempty ∧ IsOpen (J k) ∧ (J k).OrdConnected ∧ J k ⊆ Set.Ioi 0)
    (hv_diff : ∀ k, DifferentiableOn ℝ (fun q : (Fin n → ℝ) × ℝ => u k (x k q.1 q.2))
      (positiveOrthant n ×ˢ J k))
    (hv_income : ∀ k, ∀ p ∈ positiveOrthant n, ∀ m ∈ J k,
      0 < deriv (fun t => u k (x k p t)) m) :
    (HasExactAggregation x J ↔ HasParallelLinearEngelCurves x J) ∧
    (HasParallelLinearEngelCurves x J →
      HasGormanPolarFormOn u x (fun k => gormanRegion (u k) (x k) (J k))) ∧
    (HasGormanPolarFormOn u x (fun k => positiveOrthant n ×ˢ J k) →
      HasParallelLinearEngelCurves x J)

end WantedExt.Economics.IntegrabilityAggregationWanted
