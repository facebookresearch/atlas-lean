# A square system for vanishing coefficients of a multiple

Let $1\le k\le n$ be integers and let $K$ be a field of characteristic zero or of prime characteristic $p>n$. Put $d=n-k$ and choose $I\subseteq\{0,\ldots,n-1\}$ with $|I|=d$. Write $[X^i]f$ for the coefficient of $X^i$ in $f\in K[X]$.

For each $c\in K$ there is a unique tuple $(a_j)_{0\le j<d}$ in $K^d$ such that

$$
[X^i]\left((X+1)^k\left(cX^d+\sum_{j=0}^{d-1}a_j X^j\right)\right)=0
\qquad(i\in I).
$$

For $c=0$ the unique tuple is zero. When $d=0$ the tuple and the equation set are empty.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Cardinality of a finite set](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)

## Proof depends on

- [One monic multiple of minimum weight for each support](minimum-weight.md), for the minimum weight $k+1$ of a monic multiple of $(X+1)^k$ in each degree from $k$ to $n$. Weight counts nonzero coefficients.
- [Linear map](../../../modules/linear-map.md), for the map from the $d$ lower quotient coefficients to the $d$ indicated coefficients when $c=0$.
- Over a field, an injective linear map between spaces of the same finite dimension is surjective.

## Sources

- Sandro Mattarei, [*Root multiplicities and number of nonzero coefficients of a polynomial*](https://arxiv.org/pdf/math/0512239v2), arXiv:math/0512239v2 (20 January 2006), §1, Lemma 1 and the degree restriction, pp. 1–2; §2, equations (2) and (3), the homogeneous system and the assigned leading coefficient in the proof of Theorem 3, p. 4, and the extension to $n<p$, p. 5. The [arXiv record](https://arxiv.org/abs/math/0512239v2) gives the journal reference, *J. Algebra Appl.* 6 (2007), no. 3, 469–475.
- Mathlib, [`Polynomial.coeff_X_add_one_pow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Coeff.lean#L288-L289 "Polynomial.coeff_X_add_one_pow") for the entries in (3), [`Module.finrank_pi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/Constructions.lean#L288-L290 "Module.finrank_pi") for the coordinate dimensions and [`LinearMap.injective_iff_surjective_of_finrank_eq_finrank`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean#L204-L212 "LinearMap.injective_iff_surjective_of_finrank_eq_finrank") for the square linear map.
