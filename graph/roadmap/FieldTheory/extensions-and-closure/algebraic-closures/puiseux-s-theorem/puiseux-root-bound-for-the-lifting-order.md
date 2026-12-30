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

- [The lifting order and the inverse modulo the monic factor](lifting-order-and-the-inverse-modulo-the-monic-factor.md), which reduces the lifting order to the orders of the coefficients of the inverse $U$ of $G$ modulo $H$ (Definition 11 and Proposition 8, v2, p. 18)
- [An interpolation formula for the inverse modulo a separable factor](interpolation-formula-for-the-inverse-modulo-a-separable-factor.md), over a field $\overline K((X^{1/e}))$ that contains the Puiseux roots of $H$, with $F_Y(X,S)=G(X,S)H_Y(X,S)$ (Proposition 8, v2, p. 18)
- The roots of $F$ in one field $\overline K((X^{1/e}))$ of fractional Laurent series: in characteristic zero this is [Puiseux's theorem](puiseux-theorem.md); for $\operatorname{char}K>d$ it is the input that the Expansion still asks for (Poteaux–Weimann, §2.1, Definition 1, v2, pp. 4–5). The bound is proved from this input.
- [Coprimality test for polynomial separability](../../separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/separability-and-the-formal-derivative.md), for the distinct roots of $F$ and $F_Y(X,S)\ne0$
- Monicity of $H$ over $K[[X]]$ gives nonnegative $X$-order for each root, and the elementary symmetric functions of the roots then have nonnegative order (Proposition 8, v2, p. 18)

## Expansion

The reduction to the inverse modulo $H$ and the interpolation formula have pages, listed above. The existence of the Puiseux roots in positive characteristic larger than $d$ has no page of its own yet; a good expansion adds it, after comparison with Definition 1 of the article, and compares the bound with Proposition 8.

## Sources

- Adrien Poteaux and Martin Weimann, [*Computing Puiseux series: a fast divide and conquer algorithm*](https://doi.org/10.5802/ahl.97), *Annales Henri Lebesgue* **4** (2021), 1061–1102. Locators for [arXiv:1708.09067v2](https://arxiv.org/abs/1708.09067v2): hypotheses and valuation convention, p. 2; §2.1 and Definition 1, pp. 4–5; §4.2, Definition 11 and Proposition 8 with proof, p. 18.
- Mathlib, [`Polynomial.natDegree_modByMonic_lt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Div.lean#L175-L176), for the degree of the monic remainder, and [`Lagrange.eq_interpolate`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Lagrange.lean#L361-L364), for reconstructing a polynomial below the node count over a field.
