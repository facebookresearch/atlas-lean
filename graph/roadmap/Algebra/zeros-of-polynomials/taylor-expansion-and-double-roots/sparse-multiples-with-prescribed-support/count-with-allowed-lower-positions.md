# Counting multiples with zeros allowed at the chosen positions

Let $\mathbb F_q$ be a field of $q$ elements and characteristic $p$. Take integers $1\le k\le n<p$ and a set $S\subseteq\{0,\ldots,n-1\}$ of size $v$. Let $A(S)$ count the polynomials in $\mathbb F_q[X]$ of the form

$$
X^n+\sum_{j\in S}c_j X^j,\qquad c_j\in\mathbb F_q,
$$

that are divisible by $(X+1)^k$. The coefficients at positions in $S$ may vanish, and $S$ may be empty. Then

$$
A(S)=\begin{cases}
0 & v<k,\\
q^{v-k} & v\ge k.
\end{cases}
$$

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Cardinality of a finite set](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md), for the field size and the sizes of sets of exponents.

## Proof depends on

- [One monic multiple of minimum weight for each support](minimum-weight.md), for the minimum weight when $v<k$.
- [Uniqueness of quotient and remainder for a monic divisor](../../../polynomials/univariate-polynomial-arithmetic/monic-division-uniqueness.md), for uniqueness of the quotient when the remainder is zero.
- Degrees add and leading coefficients multiply in products of nonzero polynomials over a field.
- [A square system for vanishing coefficients of a multiple](square-system-for-vanishing-coefficients.md), for the homogeneous system after extending the set of coefficient conditions outside $S$ to size $n-k$ when $v\ge k$.
- An injective linear map between spaces of equal finite dimension is bijective.
- Any $n-v$ positions below $n$ extend to a set of $n-k$ positions when $v\ge k$. There are $q^{v-k}$ assignments of field values to the $v-k$ extra positions.

## Sources

- Sandro Mattarei, [*Root multiplicities and number of nonzero coefficients of a polynomial*](https://arxiv.org/pdf/math/0512239v2), arXiv:math/0512239v2 (20 January 2006), §2, equation (3), p. 4, and the proof of Theorem 4, p. 5, from the quotient correspondence to the two cases of the subset sum. The [arXiv record](https://arxiv.org/abs/math/0512239v2) gives the journal reference, *J. Algebra Appl.* 6 (2007), no. 3, 469–475.
- Mathlib, [`Polynomial.natDegree_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Domain.lean#L33-L35 "Polynomial.natDegree_mul") and [`Polynomial.leadingCoeff_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Operations.lean#L694-L700 "Polynomial.leadingCoeff_mul") for the degree and leading coefficient of the product, [`LinearMap.injective_iff_surjective_of_finrank_eq_finrank`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean#L204-L212 "LinearMap.injective_iff_surjective_of_finrank_eq_finrank") for the completed system, [`Finset.exists_superset_card_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fintype/Card.lean#L369-L371 "Finset.exists_superset_card_eq") for extending a set of positions and [`Fintype.card_fun`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fintype/BigOperators.lean#L202-L204 "Fintype.card_fun") for counting assignments.
