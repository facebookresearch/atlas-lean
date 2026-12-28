# A Puiseux-root bound for the lifting order of two factors

Let $K$ be a perfect field and let $F\in K[X,Y]$ have degree $d$ in $Y$. Suppose that the coefficients of $F$ as a polynomial in $Y$ have no common nonconstant divisor in $K[X]$, and that $F$ is separable over $K(X)$ in the variable $Y$. Assume $\operatorname{char} K=0$ or $\operatorname{char} K>d$.

Write $F=GH$ in $K[[X]][Y]$, where $G$ and $H$ have no common factor of positive $Y$-degree over $K((X))$, and $H$ is monic in $Y$ of positive degree. The **lifting order** is

$$
\kappa(G,H)=\min\{k\in\mathbb Z_{\ge 0}: X^k\in(G,H)\text{ in }K[[X]][Y]\}.
$$

Thus membership asks for $U,V\in K[[X]][Y]$ with $UG+VH=X^k$; it does not require $G(0,Y)$ and $H(0,Y)$ to be coprime.

Let $S$ range over the Puiseux series above $X=0$ satisfying $H(X,S(X))=0$, with coefficients in an algebraic closure of $K$. For a nonzero series in $\overline K((X^{1/e}))$, $\operatorname{ord}_X$ is its least exponent of $X$, so $\operatorname{ord}_X(X)=1$. Then

$$
\kappa(G,H)\ \le\ \max_{H(X,S(X))=0}\operatorname{ord}_X\!\left(\frac{\partial F}{\partial Y}(X,S(X))\right).
$$

## Depends on

- [Perfect field](../../separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/perfect-field.md) and [Coprimality test for polynomial separability](../../separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/separability-and-the-formal-derivative.md) give the field and separability hypotheses, the latter applied over $K(X)$.
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here with coefficient ring $K[[X]]$, gives the ambient polynomial ring for the ideal in Definition 11 (v2, p. 18).
- [Primitive polynomial](../../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/primitive-polynomial.md), over $K[X]$, gives the hypothesis that the coefficients of $F$ in $Y$ have no common nonconstant divisor.
- [The fraction field of the power series ring over a field](../../../../RingTheory/formal-power-series/hahn-series/formal-laurent-series-basics/field-of-fractions.md) gives the Laurent series field $K((X))$ over which $G$ and $H$ are coprime.
- [Every field has an algebraic closure](../algebraic-closure-existence.md) gives the algebraic closure of $K$ in which the Puiseux series take their coefficients.
- Poteaux–Weimann, §2.1, Definition 1 (v2, pp. 4–5), supplies the fractional Laurent series above zero under the stated characteristic bound; [Puiseux's theorem](puiseux-theorem.md) gives the characteristic-zero case over algebraically closed coefficients.

## Proof depends on

- [Bézout’s identity for a greatest common divisor](../../../../RingTheory/factorization-domains/euclidean-domains/bezout.md) over $K((X))[Y]$ supplies the relation in Definition 11 after its coefficients are multiplied by a common power of $X$ (v2, p. 18).
- Division by the monic factor $H$ gives a representative $U$ of degree less than $\deg_Y H$ in the Bézout relation, and minimality of a positive $\kappa$ prevents all its coefficients from being divisible by $X$ (Proposition 8, v2, p. 18).
- [Lagrange interpolation over a field](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/lagrange-interpolation-over-a-field.md) of $U$ at the distinct roots of $H$, over $\overline K((X^{1/e}))$, uses $F_Y(X,S)=G(X,S)H_Y(X,S)$ to express its coefficients in terms of the derivative of the full product (Proposition 8, v2, p. 18).
- Monicity of $H$ over $K[[X]]$ gives nonnegative $X$-order for each nonzero root, the valuation input for the interpolation bound (Proposition 8, v2, p. 18).

## Expansion

Formalize Definition 11 and the upper bound of Proposition 8 for the lifting order.

## Sources

- Adrien Poteaux and Martin Weimann, [*Computing Puiseux series: a fast divide and conquer algorithm*](https://doi.org/10.5802/ahl.97), *Annales Henri Lebesgue* **4** (2021), 1061–1102. Locators for [arXiv:1708.09067v2](https://arxiv.org/abs/1708.09067v2): hypotheses and valuation convention, p. 2; §2.1 and Definition 1, pp. 4–5; §4.2, Definition 11 and Proposition 8 with proof, p. 18.
- Mathlib, [`Polynomial.natDegree_modByMonic_lt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Div.lean#L175-L176), for the degree of the monic remainder, and [`Lagrange.eq_interpolate`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Lagrange.lean#L361-L364), for reconstructing a polynomial below the node count over a field.
