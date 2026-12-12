/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import MathlibExt.NumberTheory.ValuationOnePoints
public import MathlibExt.NumberTheory.ValuationOnePointsCardCommonLiftPadicValOfGradientsIndependent
public import MathlibExt.NumberTheory.ValuationOnePointsUnivariate
public import MathlibExt.NumberTheory.ValuationOnePointsSumExpectationDistinctTuplesEq

/-!
# Points of valuation 1 for a polynomial in two variables

Statements from Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for
a Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82.

`ν_p(v) = 1` is written `p ∣ v ∧ ¬ p² ∣ v` and `ν_p(v) > 1` is written `p² ∣ v` (so `v = 0` has
valuation `> 1`). A polynomial `f ∈ ℤ[x, y]` is an `MvPolynomial (Fin 2) ℤ` evaluated at `![x, y]`,
with partial derivatives `f_x = pderiv 0 f`, `f_y = pderiv 1 f`; a point of `C_f(𝔽_p)` is a pair
`0 ≤ r, s < p` with `p ∣ f(r, s)`, and its lifts are `(r + kp, s + lp)`, `0 ≤ k, l < p`.

Section 3 onwards: the paper's random variables live on the uniform probability space
`(k, l) ∈ 𝔽_p²`, so an expectation or probability is a count over `range p ×ˢ range p` divided by
`p²`. Limits `p → ∞` run over primes, through the filter `atTop ⊓ 𝓟 {p | p.Prime}`.
-/

namespace MetaMathlibExt

@[expose] public section


/-- **Common lifts of two points with dependent gradients.** Let $p$ be a prime, let
$f \in \mathbb{Z}[x, y]$ have partial derivatives $f_x$ and $f_y$, and let $(r_1, s_1)$ and
$(r_2, s_2)$ be pairs of integers in $\{0, \dots, p - 1\}$ with $p \mid f(r_i, s_i)$ for
$i = 1, 2$. Write $a_i = f_x(r_i, s_i)$, $b_i = f_y(r_i, s_i)$ and $c_i = f(r_i, s_i)/p$.
Suppose that for each $i$ the integers $a_i$ and $b_i$ are not both divisible by $p$, and that
$p \mid a_1 b_2 - b_1 a_2$. Write $F_i(k, l) = f(r_i + kp, s_i + lp)$, and among the pairs
$(k, l)$ with $0 \le k, l < p$ let $n_1$ be the number with $p \mid F_i(k, l)$ and
$p^2 \nmid F_i(k, l)$ for both $i$, let $n_2$ be the number with $p^2 \mid F_1(k, l)$,
$p \mid F_2(k, l)$ and $p^2 \nmid F_2(k, l)$, and let $n_3$ be the number with
$p^2 \mid F_1(k, l)$ and $p^2 \mid F_2(k, l)$. If $p$ divides both $a_1 c_2 - c_1 a_2$ and
$b_1 c_2 - c_1 b_2$ (the matrix with rows $(a_i, b_i, c_i)$ has rank $1$ modulo $p$), then
$n_1 = p(p - 1)$, $n_2 = 0$ and $n_3 = p$. Otherwise (rank $2$) $n_1 = p(p - 2)$, $n_2 = p$
and $n_3 = 0$.

The source assumes only that $f$ has no zero modulo $p^2$ at which $f_x \equiv f_y \equiv 0
\pmod p$ and that one column is non-zero. The counts need both gradients $(a_i, b_i)$ non-zero
modulo $p$, which the paper's Case 2 uses. Without this they fail for $f = -x^2 + y^2 - x - 1$,
$p = 3$, $(r_1, s_1) = (0, 1)$, $(r_2, s_2) = (1, 0)$: the gradient vanishes at $(1, 0)$, the
rank is $2$, and $(n_1, n_2, n_3) = (6, 3, 0)$ rather than $(3, 3, 0)$.

Source: Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a
Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82,
Proposition 4 (`integers-2026-A82-prop-4`). -/
public theorem_wanted card_common_lift_padicVal_of_gradients_dependent {p : ℕ} (hp : p.Prime)
    (f : MvPolynomial (Fin 2) ℤ) {r₁ s₁ r₂ s₂ : ℕ} (hr₁ : r₁ < p) (hs₁ : s₁ < p) (hr₂ : r₂ < p)
    (hs₂ : s₂ < p) (h₁ : (p : ℤ) ∣ MvPolynomial.eval ![(r₁ : ℤ), s₁] f)
    (h₂ : (p : ℤ) ∣ MvPolynomial.eval ![(r₂ : ℤ), s₂] f)
    (hns₁ : ¬ ((p : ℤ) ∣ MvPolynomial.eval ![(r₁ : ℤ), s₁] (MvPolynomial.pderiv 0 f) ∧
      (p : ℤ) ∣ MvPolynomial.eval ![(r₁ : ℤ), s₁] (MvPolynomial.pderiv 1 f)))
    (hns₂ : ¬ ((p : ℤ) ∣ MvPolynomial.eval ![(r₂ : ℤ), s₂] (MvPolynomial.pderiv 0 f) ∧
      (p : ℤ) ∣ MvPolynomial.eval ![(r₂ : ℤ), s₂] (MvPolynomial.pderiv 1 f)))
    (hdep : (p : ℤ) ∣
      MvPolynomial.eval ![(r₁ : ℤ), s₁] (MvPolynomial.pderiv 0 f) *
          MvPolynomial.eval ![(r₂ : ℤ), s₂] (MvPolynomial.pderiv 1 f) -
        MvPolynomial.eval ![(r₁ : ℤ), s₁] (MvPolynomial.pderiv 1 f) *
          MvPolynomial.eval ![(r₂ : ℤ), s₂] (MvPolynomial.pderiv 0 f)) :
    let a₁ := MvPolynomial.eval ![(r₁ : ℤ), s₁] (MvPolynomial.pderiv 0 f)
    let b₁ := MvPolynomial.eval ![(r₁ : ℤ), s₁] (MvPolynomial.pderiv 1 f)
    let c₁ := MvPolynomial.eval ![(r₁ : ℤ), s₁] f / p
    let a₂ := MvPolynomial.eval ![(r₂ : ℤ), s₂] (MvPolynomial.pderiv 0 f)
    let b₂ := MvPolynomial.eval ![(r₂ : ℤ), s₂] (MvPolynomial.pderiv 1 f)
    let c₂ := MvPolynomial.eval ![(r₂ : ℤ), s₂] f / p
    let rankOne : Prop := (p : ℤ) ∣ a₁ * c₂ - c₁ * a₂ ∧ (p : ℤ) ∣ b₁ * c₂ - c₁ * b₂
    let F₁ : ℕ × ℕ → ℤ := fun kl =>
      MvPolynomial.eval ![(r₁ : ℤ) + kl.1 * p, (s₁ : ℤ) + kl.2 * p] f
    let F₂ : ℕ × ℕ → ℤ := fun kl =>
      MvPolynomial.eval ![(r₂ : ℤ) + kl.1 * p, (s₂ : ℤ) + kl.2 * p] f
    let one : ℤ → Prop := fun v => (p : ℤ) ∣ v ∧ ¬ (p : ℤ) ^ 2 ∣ v
    let n₁ := ((Finset.range p ×ˢ Finset.range p).filter fun kl : ℕ × ℕ =>
      one (F₁ kl) ∧ one (F₂ kl)).card
    let n₂ := ((Finset.range p ×ˢ Finset.range p).filter fun kl : ℕ × ℕ =>
      (p : ℤ) ^ 2 ∣ F₁ kl ∧ one (F₂ kl)).card
    let n₃ := ((Finset.range p ×ˢ Finset.range p).filter fun kl : ℕ × ℕ =>
      (p : ℤ) ^ 2 ∣ F₁ kl ∧ (p : ℤ) ^ 2 ∣ F₂ kl).card
    (rankOne → n₁ = p * (p - 1) ∧ n₂ = 0 ∧ n₃ = p) ∧
      (¬ rankOne → n₁ = p * (p - 2) ∧ n₂ = p ∧ n₃ = 0)

/-- **$C_f(\mathbb{F}_p)$ has at most $p^2$ points.** For every $f \in \mathbb{Z}[x, y]$ and
every natural number $p$, the set $C_f(\mathbb{F}_p)$ of pairs $(r, s)$ of natural numbers with
$r, s < p$ such that $p$ divides $f(r, s)$ has at most $p^2$ elements.

Source: Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a
Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82, Section 1 (definition of
`C_f(𝔽_p)`). -/
public theorem valuationCurvePoints_card_le (f : MvPolynomial (Fin 2) ℤ) (p : ℕ) :
    (valuationCurvePoints f p).card ≤ p ^ 2 := by
  classical
  unfold valuationCurvePoints
  refine (Finset.card_filter_le _ _).trans ?_
  simp [Finset.card_product, sq]

/-- **The rank-two tuple count vanishes for $k = 1$.** For every $f \in \mathbb{Z}[x, y]$ and
every prime $p$, the rank-two tuple count $m_1(f, p)$ is $0$: a matrix with a single row has rank
at most $1$.

Source: Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a
Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82, Section 1 ("For `k = 1`, we
observe that `m_k(f, p) = 0` trivially"). -/
public theorem valuationRankTwoTupleCount_one (f : MvPolynomial (Fin 2) ℤ) (p : ℕ)
    [Fact p.Prime] : valuationRankTwoTupleCount f p 1 = 0 := by
  classical
  unfold valuationRankTwoTupleCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro P - ⟨h, -⟩
  have hle := Matrix.rank_le_height (Matrix.of fun i j => valuationRow f p (P i) j)
  rw [h] at hle
  exact absurd hle (by decide)

/-- **The common lift count is at most $p^2$.** For every $f \in \mathbb{Z}[x, y]$, all natural
numbers $p$ and $k$ and every $k$-tuple $P$ of pairs of natural numbers, the common lift count of
$P$ is at most $p^2$.

Source: Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a
Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82, Section 3 (definition of the
indicator random variables `Y_{x,y}`). -/
public theorem valuationCommonLiftCount_le (f : MvPolynomial (Fin 2) ℤ) (p k : ℕ)
    (P : Fin k → ℕ × ℕ) : valuationCommonLiftCount f p k P ≤ p ^ 2 := by
  classical
  unfold valuationCommonLiftCount
  refine (Finset.card_filter_le _ _).trans ?_
  simp [Finset.card_product, sq]

/-- **Count of points of high valuation in a square.** For a polynomial $f \in \mathbb{Z}[x, y]$
and natural numbers $p$, $k$ and $l$, $X(k, l)$ is the number of points $(x, y)$ of the square
$\{kp, \dots, kp + p - 1\} \times \{lp, \dots, lp + p - 1\}$ with $p^2 \mid f(x, y)$. For a
prime $p$ this is the condition $\nu_p(f(x, y)) > 1$, where points with $f(x, y) = 0$ count.

Source: Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a
Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82, Section 1, eq. (1). -/
public noncomputable def valuationSquareCount (f : MvPolynomial (Fin 2) ℤ) (p k l : ℕ) : ℕ := by
  classical exact
    ((Finset.range p ×ˢ Finset.range p).filter fun xy : ℕ × ℕ =>
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval ![((k * p + xy.1 : ℕ) : ℤ), ((l * p + xy.2 : ℕ) : ℤ)] f).card

/-- **Trivial bound for the square count.** For every polynomial $f \in \mathbb{Z}[x, y]$ and all
natural numbers $p$, $k$ and $l$, the number $X(k, l)$ of points $(x, y)$ of the square
$\{kp, \dots, kp + p - 1\} \times \{lp, \dots, lp + p - 1\}$ with $p^2 \mid f(x, y)$ is at most
$p^2$.

Source: Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a
Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82, Section 1, eq. (1). -/
public theorem valuationSquareCount_le (f : MvPolynomial (Fin 2) ℤ) (p k l : ℕ) :
    valuationSquareCount f p k l ≤ p ^ 2 := by
  classical
  unfold valuationSquareCount
  refine (Finset.card_filter_le _ _).trans ?_
  simp [Finset.card_product, sq]

/-- **Rajkumar–Shubham Conjecture 1.** For $f \in \mathbb{Z}[x, y]$, the proposition that for
every $k \ge 2$, $m_k(f, p)/p^2 \to 1$ as $p \to \infty$ through the primes, where $m_k(f, p)$ is
the rank-two tuple count.

Source: Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a
Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82, Section 1, Conjecture 1,
eq. (3). -/
public def ValuationConjectureOne (f : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ k ≥ 2, Filter.Tendsto (fun p : ℕ => (valuationRankTwoTupleCount f p k : ℝ) / (p : ℝ) ^ 2)
    (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (nhds 1)

/-- **Sums of expectations over distinct tuples tend to one.** Let $f \in \mathbb{Z}[x, y]$ have
partial derivatives $f_x$ and $f_y$, and for a prime $p$ let $C_f(\mathbb{F}_p)$ be the set of
pairs of integers $0 \le r, s < p$ with $p \mid f(r, s)$. Suppose that there is a natural number
$P_0$ such that for every prime $p \ge P_0$ and all integers $x, y$, the integers $f(x, y)$,
$f_x(x, y)$ and $f_y(x, y)$ are not all divisible by $p$; that $|C_f(\mathbb{F}_p)|/p \to 1$ as
$p \to \infty$ through the primes; and that Conjecture 1 holds for $f$. For a tuple $P$ of points
of $C_f(\mathbb{F}_p)$, let $N(P)$ be the number of pairs $(a, b)$ with $0 \le a, b < p$ such that
$p^2 \mid f(r + ap, s + bp)$ for every point $(r, s)$ of $P$. Then for every $k \ge 1$,
$\sum_P N(P)/p^2 \to 1$ as $p \to \infty$ through the primes, where $P$ runs over the $k$-tuples
of pairwise distinct points of $C_f(\mathbb{F}_p)$.

In the paper's notation the sum is $\sum_{l_1 \ne \dots \ne l_k} E[Y_{l_1} \cdots Y_{l_k}]$.
The paper's proof takes $|C_f(\mathbb{F}_p)|/p \to 1$ from the Hasse–Weil bounds, which need an
irreducibility hypothesis the paper does not state; it is assumed directly here.

Source: Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a
Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82, Corollary 5
(`integers-2026-A82-cor-5`), under the standing assumption of Section 3. -/
public theorem_wanted tendsto_sum_expectation_distinct_tuples (f : MvPolynomial (Fin 2) ℤ)
    (hsing : ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p → ∀ x y : ℤ,
      ¬ ((p : ℤ) ∣ MvPolynomial.eval ![x, y] f ∧
        (p : ℤ) ∣ MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 0 f) ∧
        (p : ℤ) ∣ MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 1 f)))
    (hcurve : Filter.Tendsto (fun p : ℕ => ((valuationCurvePoints f p).card : ℝ) / p)
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (nhds 1))
    (hconj : ValuationConjectureOne f) {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (fun p : ℕ =>
        ∑ P ∈ valuationDistinctTuples f p k, (valuationCommonLiftCount f p k P : ℝ) / (p : ℝ) ^ 2)
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (nhds 1)

/-- **Poisson limit for points of valuation $> 1$.** Let $f \in \mathbb{Z}[x, y]$ have partial
derivatives $f_x$ and $f_y$, and for a prime $p$ let $C_f(\mathbb{F}_p)$ be the set of pairs of
integers $0 \le r, s < p$ with $p \mid f(r, s)$. Suppose that there is a natural number $P_0$
such that for every prime $p \ge P_0$ and all integers $x, y$, the integers $f(x, y)$,
$f_x(x, y)$ and $f_y(x, y)$ are not all divisible by $p$; that $|C_f(\mathbb{F}_p)|/p \to 1$ as
$p \to \infty$ through the primes; and that Conjecture 1 holds for $f$. For $0 \le k, l < p$ let
$X(k, l)$ be the number of points $(x, y)$ of the square
$\{kp, \dots, kp + p - 1\} \times \{lp, \dots, lp + p - 1\}$ with $p^2 \mid f(x, y)$. Then for
every $j \ge 0$,
$$
\frac{\#\{(k, l) : 0 \le k, l < p,\ X(k, l) = j\}}{p^2} \to \frac{e^{-1}}{j!}
$$
as $p \to \infty$ through the primes. That is, for $(k, l)$ uniformly random in
$\{0, \dots, p - 1\}^2$, $X(k, l)$ converges in distribution to a Poisson variable with
parameter $1$ (for $\mathbb{N}$-valued variables, pointwise convergence of the mass functions is
convergence in distribution).

The hypothesis $|C_f(\mathbb{F}_p)|/p \to 1$ is the Hasse–Weil input of the paper's proof,
assumed directly, as in the companion statement about sums over distinct tuples.

Source: Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a
Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82, Theorem 1
(`integers-2026-A82-thm-1`). -/
public theorem_wanted tendsto_valuationSquareCount_poisson (f : MvPolynomial (Fin 2) ℤ)
    (hsing : ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p → ∀ x y : ℤ,
      ¬ ((p : ℤ) ∣ MvPolynomial.eval ![x, y] f ∧
        (p : ℤ) ∣ MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 0 f) ∧
        (p : ℤ) ∣ MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 1 f)))
    (hcurve : Filter.Tendsto (fun p : ℕ => ((valuationCurvePoints f p).card : ℝ) / p)
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (nhds 1))
    (hconj : ValuationConjectureOne f) (j : ℕ) :
    Filter.Tendsto (fun p : ℕ =>
        (((Finset.range p ×ˢ Finset.range p).filter fun kl : ℕ × ℕ =>
          valuationSquareCount f p kl.1 kl.2 = j).card : ℝ) / (p : ℝ) ^ 2)
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime})
      (nhds (Real.exp (-1) / (j.factorial : ℝ)))

end

end MetaMathlibExt
