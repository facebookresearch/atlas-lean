/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Polynomial linear difference operators

Finite sums of powers of the forward shift with polynomial coefficients, acting on sequences
indexed by the natural numbers. The forward-difference coefficients also determine an indicial
polynomial at infinity.
-/

@[expose] public section

namespace MathlibExt.Combinatorics

/-- An order-`d` linear difference operator over $K[n]$, specified by the coefficient of each
power of the forward shift through `d`. The last coefficient is nonzero, so `d` is the actual
order.

Source: ATLAS, *Linear difference operator with polynomial coefficients*
(`af_dfada6e164e9ffa4e0f50272`); M. Petkovšek, *Hypergeometric solutions of linear
recurrences with polynomial coefficients*, J. Symbolic Comput. 14 (1992),
https://doi.org/10.1016/0747-7171(92)90038-6. The page states it for a field $K$ of
characteristic $0$; the case of a semiring $K$ is introduced here. -/
structure PolynomialDifferenceOperator (K : Type*) [Semiring K] (d : ℕ) where
  /-- Coefficients in the forward-shift basis, in increasing order. -/
  coeff : Fin (d + 1) → Polynomial K
  /-- The coefficient of the highest shift is nonzero. -/
  coeff_last_ne_zero : coeff (Fin.last d) ≠ 0

namespace PolynomialDifferenceOperator

variable {K : Type*} {d : ℕ}

/-- Apply the operator with coefficients $p_i$ to a sequence `u` by the finite sum
$\sum_{i=0}^d p_i(n)u(n+i)$.

Source: ATLAS, *Linear difference operator with polynomial coefficients*
(`af_dfada6e164e9ffa4e0f50272`), formula for the action on sequences, stated there for a field
$K$ of characteristic $0$; the case of a semiring $K$ is introduced here. -/
def apply [Semiring K] (L : PolynomialDifferenceOperator K d) (u : ℕ → K) (n : ℕ) : K :=
  ∑ i : Fin (d + 1), (L.coeff i).eval (n : K) * u (n + i.val)

/-- The coefficient $q_j$ in the forward-difference basis: the sum of $\binom{i}{j} p_i$ over
$j \le i \le d$, where $p_i$ is the coefficient of the $i$-th power of the forward shift.

Source: ATLAS, *Linear difference operator with polynomial coefficients*
(`af_dfada6e164e9ffa4e0f50272`), formula for $q_j$, stated there for a field $K$ of
characteristic $0$; the case of a semiring $K$ is introduced here. -/
noncomputable def differenceCoeff [Semiring K] (L : PolynomialDifferenceOperator K d)
    (j : Fin (d + 1)) : Polynomial K :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => j ≤ i),
    Polynomial.C (Nat.choose i.val j.val : K) * L.coeff i

/-- The degree of $q_j$ minus `j`, with the value `⊥` for the zero coefficient. The subtraction
is in `ℤ` so negative offsets are retained.

Source: ATLAS, *Linear difference operator with polynomial coefficients*
(`af_dfada6e164e9ffa4e0f50272`), formula for the degree offset, stated there for a field $K$
of characteristic $0$; the case of a semiring $K$ is introduced here. -/
noncomputable def degreeOffset [Semiring K] (L : PolynomialDifferenceOperator K d)
    (j : Fin (d + 1)) : WithBot ℤ := by
  classical
  exact if L.differenceCoeff j = 0 then ⊥ else
    ↑(((L.differenceCoeff j).natDegree : ℤ) - (j.val : ℤ))

/-- The largest degree offset among the forward-difference coefficients.

Source: ATLAS, *Linear difference operator with polynomial coefficients*
(`af_dfada6e164e9ffa4e0f50272`), formula for $b$, stated there for a field $K$ of
characteristic $0$; the case of a semiring $K$ is introduced here. -/
noncomputable def maxDegreeOffset [Semiring K] (L : PolynomialDifferenceOperator K d) : WithBot ℤ :=
  (Finset.univ : Finset (Fin (d + 1))).sup L.degreeOffset

/-- Let $q_j$ be the forward-difference coefficients and let $b$ be the maximum of
$\deg q_j - j$, with offset `⊥` for $q_j = 0$. The indicial polynomial at infinity is the sum of
$\operatorname{lc}(q_j)X(X-1)\cdots(X-j+1)$ over indices with offset $b$. The empty product
for $j = 0$ is $1$.

Source: ATLAS, *Linear difference operator with polynomial coefficients*
(`af_dfada6e164e9ffa4e0f50272`), formula for the indicial polynomial at infinity, stated there
for a field $K$ of characteristic $0$; the case of a ring $K$ is introduced here. -/
noncomputable def indicialPolynomial [Ring K] (L : PolynomialDifferenceOperator K d) :
    Polynomial K := by
  classical
  exact ∑ j ∈ Finset.univ.filter (fun j => L.degreeOffset j = L.maxDegreeOffset),
    Polynomial.C (L.differenceCoeff j).leadingCoeff * descPochhammer K j.val

end PolynomialDifferenceOperator
end MathlibExt.Combinatorics
