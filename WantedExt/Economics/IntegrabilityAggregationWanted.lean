/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Consumer.BudgetSet
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Integrability of demand and Gorman aggregation

Statements of the Hurwicz–Uzawa integrability theorem and of Gorman's aggregation theorem
(exact aggregation, parallel linear Engel curves and the Gorman form). Commodity bundles and
prices are real vectors with one coordinate per commodity, and a demand function assigns a
bundle to every price vector and income.
-/

set_option autoImplicit false

namespace WantedExt.Economics.IntegrabilityAggregationWanted

open Matrix

-- The nonnegative orthant of commodity bundles: every coordinate is nonnegative.
private def nonnegOrthant (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i}

-- The strictly positive orthant of prices: every coordinate is positive.
private def positiveOrthant (n : ℕ) : Set (Fin n → ℝ) := {p | ∀ i, 0 < p i}

-- The price–income domain: positive prices and positive income.
private def priceIncomeDomain (n : ℕ) : Set ((Fin n → ℝ) × ℝ) :=
  {q | q.1 ∈ positiveOrthant n ∧ 0 < q.2}

-- The budget set: nonnegative bundles costing at most the income at the given prices,
-- reusing the shared consumer budget-set definition.
private def budgetSet {n : ℕ} (p : Fin n → ℝ) (m : ℝ) : Set (Fin n → ℝ) :=
  MathlibExt.Economics.Consumer.budgetSet (nonnegOrthant n) p m

-- Budget balance (Walras' law) on the price–income domain.
private def SatisfiesBudgetBalance {n : ℕ} (h : (Fin n → ℝ) → ℝ → Fin n → ℝ) : Prop :=
  ∀ p m, (p, m) ∈ priceIncomeDomain n → p ⬝ᵥ h p m = m

-- Homogeneity of degree zero on the price–income domain.
private def IsHomogeneousOfDegreeZero {n : ℕ} (h : (Fin n → ℝ) → ℝ → Fin n → ℝ) : Prop :=
  ∀ p m, (p, m) ∈ priceIncomeDomain n → ∀ c : ℝ, 0 < c →
    h (fun i => c * p i) (c * m) = h p m

-- The demand function is rationalized by the utility function: at every point of the
-- price–income domain its value is the unique maximizer of the utility over the budget set.
private def IsRationalizedBy {n : ℕ} (h : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (u : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ p m, (p, m) ∈ priceIncomeDomain n →
    h p m ∈ budgetSet p m ∧ ∀ x ∈ budgetSet p m, x ≠ h p m → u x < u (h p m)

-- The price partial derivative of the i-th demand in the j-th price, as a one-variable
-- derivative (zero where it does not exist).
private noncomputable def priceDeriv {n : ℕ} (h : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (p : Fin n → ℝ) (m : ℝ) (i j : Fin n) : ℝ :=
  deriv (fun t => h (Function.update p j t) m i) (p j)

-- The income partial derivative of the i-th demand, as a one-variable derivative (zero
-- where it does not exist).
private noncomputable def incomeDeriv {n : ℕ} (h : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (p : Fin n → ℝ) (m : ℝ) (i : Fin n) : ℝ :=
  deriv (fun t => h p t i) m

-- The Slutsky matrix entry: price derivative plus the j-th demand times the income derivative.
private noncomputable def slutskyEntry {n : ℕ} (h : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (p : Fin n → ℝ) (m : ℝ) (i j : Fin n) : ℝ :=
  priceDeriv h p m i j + h p m j * incomeDeriv h p m i

/-- **Hurwicz–Uzawa integrability theorem.** Let $n$ be a natural number, let
$\mathbb{R}^n_{+}$ and $\mathbb{R}^n_{++}$ be the sets of vectors in $\mathbb{R}^n$ with all
coordinates nonnegative and positive, let $\Omega = \mathbb{R}^n_{++} \times (0, \infty)$, and
for $(p, m) \in \Omega$ let $B(p, m) = \lbrace x \in \mathbb{R}^n_{+} : p \cdot x \le m \rbrace$.
Let $h : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}^n$, write $h_i$ for its coordinates,
let $\partial h_i / \partial p_j \,(p, m)$ be the derivative of $t \mapsto h_i(p', m)$ at
$t = p_j$, where $p'$ is $p$ with its $j$-th coordinate replaced by $t$, and let
$\partial h_i / \partial m \,(p, m)$ be the derivative of $t \mapsto h_i(p, t)$ at $t = m$
(each taken to be $0$ where the derivative does not exist). Let
$S_{ij}(p, m) = \partial h_i / \partial p_j \,(p, m)$
$+ h_j(p, m)\, \partial h_i / \partial m \,(p, m)$.
Assume that:

1. $h_i(p, m) \ge 0$ for all $i$ and all $(p, m) \in \Omega$;
2. $(p, m) \mapsto h(p, m)$ is continuously differentiable on $\Omega$;
3. (budget balance) $p \cdot h(p, m) = m$ for all $(p, m) \in \Omega$;
4. (homogeneity) $h(c p, c m) = h(p, m)$ for all $(p, m) \in \Omega$ and all $c > 0$;
5. (symmetry) $S_{ij}(p, m) = S_{ji}(p, m)$ for all $i, j$ and all $(p, m) \in \Omega$;
6. (negative semidefiniteness) $\sum_{i} \sum_{j} v_i\, S_{ij}(p, m)\, v_j \le 0$ for all
   $v \in \mathbb{R}^n$ and all $(p, m) \in \Omega$;
7. (bounded income effects) for every $\bar p \in \mathbb{R}^n_{++}$ there are a neighborhood
   $U$ of $\bar p$ in $\mathbb{R}^n$ and a constant $M$ such that
   $\lvert \partial h_i / \partial m \,(p, m) \rvert \le M$ for all $i$, all $p \in U$ and all
   $m > 0$.

Then there is a function $u : \mathbb{R}^n \to \mathbb{R}$ that is upper semicontinuous on
$\mathbb{R}^n_{+}$, nondecreasing on $\mathbb{R}^n_{+}$ for the coordinatewise order, and
quasiconcave on $\mathbb{R}^n_{+}$ (its upper level sets within $\mathbb{R}^n_{+}$ are
convex), such that for every $(p, m) \in \Omega$ the bundle $h(p, m)$ lies in $B(p, m)$ and
$u(x) < u(h(p, m))$ for every other $x \in B(p, m)$.

Sources: G. A. Jehle and P. J. Reny, *Advanced Microeconomic Theory*, 3rd ed., Pearson, 2011,
Section 2.2, Theorem 2.6 (the integrability theorem and its proof, pp. 87–90) and Theorem 2.5
(budget balancedness and symmetry imply homogeneity, p. 85); L. Hurwicz and H. Uzawa,
"On the integrability of demand functions", in J. S. Chipman, L. Hurwicz, M. K. Richter and
H. F. Sonnenschein (eds.), *Preferences, Utility, and Demand*, Harcourt Brace Jovanovich, 1971,
Ch. 6, the integrability theorem with bounded income effects (not read; unverified);
A. Mas-Colell, M. D. Whinston and J. R. Green, *Microeconomic Theory*, Oxford University Press,
1995, Section 3.H (not read; unverified). -/
public theorem_wanted hurwicz_uzawa_integrability {n : ℕ}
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

-- Local nonsatiation on the nonnegative orthant: arbitrarily close to every nonnegative
-- bundle there is a nonnegative bundle with strictly higher utility.
private def IsLocallyNonsatiated {n : ℕ} (u : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x ∈ nonnegOrthant n, ∀ ε : ℝ, 0 < ε →
    ∃ y ∈ nonnegOrthant n, dist y x < ε ∧ u x < u y

-- Exact aggregation on P × ∏ J_k: the sum of individual demands depends on incomes only
-- through their sum.
private def HasExactAggregationOn {n I : ℕ} (P : Set (Fin n → ℝ)) (J : Fin I → Set ℝ)
    (x : Fin I → (Fin n → ℝ) → ℝ → Fin n → ℝ) : Prop :=
  ∃ X : (Fin n → ℝ) → ℝ → Fin n → ℝ, ∀ p ∈ P, ∀ ms : Fin I → ℝ,
    (∀ k, ms k ∈ J k) → ∑ k, x k p (ms k) = X p (∑ k, ms k)

-- Parallel linear Engel curves on P × J_k: each demand is affine in income with a slope
-- common to all consumers.
private def HasParallelLinearEngelCurvesOn {n I : ℕ} (P : Set (Fin n → ℝ)) (J : Fin I → Set ℝ)
    (x : Fin I → (Fin n → ℝ) → ℝ → Fin n → ℝ) : Prop :=
  ∃ a : Fin I → (Fin n → ℝ) → Fin n → ℝ, ∃ b : (Fin n → ℝ) → Fin n → ℝ,
    ∀ k, ∀ p ∈ P, ∀ m ∈ J k, x k p m = a k p + m • b p

-- Gorman polar form with a common wealth coefficient on P × J_k.
private def HasCommonGormanFormOn {n I : ℕ} (P : Set (Fin n → ℝ)) (J : Fin I → Set ℝ)
    (u : Fin I → (Fin n → ℝ) → ℝ) (x : Fin I → (Fin n → ℝ) → ℝ → Fin n → ℝ) : Prop :=
  ∃ c : Fin I → (Fin n → ℝ) → ℝ, ∃ d : (Fin n → ℝ) → ℝ, ∃ F : Fin I → ℝ → ℝ,
    ∃ D : Fin I → Set ℝ,
    (∀ k, DifferentiableOn ℝ (c k) P) ∧
    DifferentiableOn ℝ d P ∧ (∀ p ∈ P, 0 < d p) ∧
    (∀ k, IsOpen (D k) ∧ (D k).OrdConnected ∧ DifferentiableOn ℝ (F k) (D k) ∧
      ∀ t ∈ D k, 0 < deriv (F k) t) ∧
    ∀ k, ∀ p ∈ P, ∀ m ∈ J k,
      c k p + d p * m ∈ D k ∧ u k (x k p m) = F k (c k p + d p * m)

/-- **Gorman's aggregation theorem.** Let $n$ and $I \ge 2$ be natural numbers, let
$\mathbb{R}^n_{+}$ and $\mathbb{R}^n_{++}$ be the sets of vectors in $\mathbb{R}^n$ with all
coordinates nonnegative and positive, let $\Omega = \mathbb{R}^n_{++} \times (0, \infty)$, and
for $(p, m) \in \Omega$ let $B(p, m) = \lbrace z \in \mathbb{R}^n_{+} : p \cdot z \le m \rbrace$.
Let $P \subseteq \mathbb{R}^n_{++}$ be a nonempty open set of prices, and for each consumer
$k = 1, \dots, I$ let $J_k \subseteq (0, \infty)$ be a nonempty open income interval and let
$x^k : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}^n$ be continuously differentiable on
$\Omega$ with nonnegative coordinates on $\Omega$. Consider the following conditions on
$P \times \prod_{k=1}^{I} J_k$:

(1) (exact aggregation) there is $X : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}^n$ such
that $\sum_{k} x^k(p, m_k) = X(p, \sum_{k} m_k)$ for every $p \in P$ and every
$(m_1, \dots, m_I) \in \prod_{k=1}^{I} J_k$;

(2) (parallel linear Engel curves) there are functions $a^1, \dots, a^I$ and $b$ from
$\mathbb{R}^n$ to $\mathbb{R}^n$ such that $x^k(p, m) = a^k(p) + m\, b(p)$ for every $k$,
every $p \in P$ and every $m \in J_k$.

Then:

(a) conditions (1) and (2) are equivalent;

(b) if each consumer $k$ has a utility function $u_k : \mathbb{R}^n \to \mathbb{R}$ that is
continuous and locally nonsatiated on $\mathbb{R}^n_{+}$ (arbitrarily close to every
$z \in \mathbb{R}^n_{+}$ in the maximum norm there is $z' \in \mathbb{R}^n_{+}$ with
$u_k(z) < u_k(z')$), such that for every $(p, m) \in \Omega$ the bundle $x^k(p, m)$ is the
unique maximizer of $u_k$ over $B(p, m)$, and such that the indirect utility
$v_k(p, m) = u_k(x^k(p, m))$ has the Gorman polar form on $P \times J_k$ with a common
wealth coefficient: there are functions $c_1, \dots, c_I, d : \mathbb{R}^n \to \mathbb{R}$
differentiable on $P$ with $d > 0$ on $P$, and for each $k$ an open interval $D_k \subseteq
\mathbb{R}$ and a function $F_k : \mathbb{R} \to \mathbb{R}$ differentiable on $D_k$ with
positive derivative there, such that $c_k(p) + d(p)\, m \in D_k$ and
$v_k(p, m) = F_k(c_k(p) + d(p)\, m)$ for all $p \in P$ and $m \in J_k$, then condition (2)
(and hence condition (1)) holds on $P \times \prod_{k=1}^{I} J_k$.

Source: A. Mas-Colell, M. D. Whinston and J. R. Green, *Microeconomic Theory*, Oxford
University Press, 1995, Chapter 4, Section 4.B: the wealth-redistribution argument leading to
condition (4.B.1) (pp. 106–107, equivalence of (1) and (2)) and Proposition 4.B.1 with
Exercise 4.B.1 (p. 107, sufficiency of the Gorman polar form via Roy's identity). -/
public theorem_wanted gorman_polar_form_aggregation {n I : ℕ} (hI : 2 ≤ I)
    (P : Set (Fin n → ℝ)) (hP_open : IsOpen P) (hP_ne : P.Nonempty)
    (hP_sub : P ⊆ positiveOrthant n)
    (J : Fin I → Set ℝ) (hJ_open : ∀ k, IsOpen (J k)) (hJ_ne : ∀ k, (J k).Nonempty)
    (hJ_conn : ∀ k, (J k).OrdConnected) (hJ_pos : ∀ k, ∀ m ∈ J k, 0 < m)
    (x : Fin I → (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (hx_nonneg : ∀ k, ∀ p m, (p, m) ∈ priceIncomeDomain n → ∀ i, 0 ≤ x k p m i)
    (hx_C1 : ∀ k, ContDiffOn ℝ 1 (fun q : (Fin n → ℝ) × ℝ => x k q.1 q.2)
      (priceIncomeDomain n)) :
    (HasExactAggregationOn P J x ↔ HasParallelLinearEngelCurvesOn P J x) ∧
      (∀ u : Fin I → (Fin n → ℝ) → ℝ,
        (∀ k, ContinuousOn (u k) (nonnegOrthant n)) →
        (∀ k, IsLocallyNonsatiated (u k)) →
        (∀ k, IsRationalizedBy (x k) (u k)) →
        HasCommonGormanFormOn P J u x →
        HasParallelLinearEngelCurvesOn P J x)

end WantedExt.Economics.IntegrabilityAggregationWanted
