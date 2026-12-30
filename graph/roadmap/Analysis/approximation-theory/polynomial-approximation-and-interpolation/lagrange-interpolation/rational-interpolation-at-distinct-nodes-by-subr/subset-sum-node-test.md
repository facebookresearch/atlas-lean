# A node test for rational interpolation by subset sums

Let $K$ be a field, $a,b$ nonnegative integers and $\ell=a+b$. Let $X\subseteq K$ consist of $\ell+1$ distinct nodes. Prescribe a value $y_x\in K$ for each $x\in X$, with at least one value nonzero. In $K[t]$ take $\deg 0=-\infty$.

For disjoint subsets $V,U$ of $X$ put $R(V,U)=\prod_{v\in V}\prod_{u\in U}(v-u)$. These scalars are nonzero. For each integer $0\le j\le a$ define two polynomials, taking empty products to be $1$:

$$
A_j(t)=\sum_{\substack{U\subseteq X\\|U|=j}}
\frac{\displaystyle\prod_{u\in U}(t-u)\prod_{v\in X\setminus U}y_v}
     {R(X\setminus U,U)},
\qquad
B_j(t)=\sum_{\substack{V\subseteq X\\|V|=\ell-j}}
\frac{\displaystyle\prod_{v\in V}\bigl((v-t)y_v\bigr)}
     {R(V,X\setminus V)}.
$$

Assume that at least one $A_j$ in this range is nonzero as a polynomial. Let $d$ be the largest such index.

An interpolant is an element of $K(t)$ with a representation $P/Q$ by polynomials in $K[t]$ satisfying

$$
\deg P\le a,\qquad \deg Q\le b,\qquad
Q(x)\ne0\ \text{and}\ P(x)=y_xQ(x)\quad(x\in X).
$$

D’Andrea, Krick and Szanto state in Theorem 3.1 that $\deg B_d\le b$ even when $d < a$, and that an interpolant exists if and only if $B_d(x)\ne0$ for every $x\in X$. In that case they give $A_d/B_d$ as a representation of the [unique interpolant](uniqueness-at-distinct-nodes.md).

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Finite set](../../../../../SetTheory/finite-sets/finite-set.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Degree from the largest exponent](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/degree-from-the-largest-exponent/statement.md)
- [Polynomial fractions with regular denominators](../../../../../FieldTheory/transcendental-extensions/rational-functions-over-a-commutative-ring/total-fractions.md)

## Proof depends on

- [Sylvester’s single sum for the interpolation subresultant](subresultant-single-sum.md)
- [Sylvester’s single sum for the interpolation cofactor at every order](cofactor-identity-at-every-order.md)
- [Reconstructing a rational interpolant from a subresultant](subresultant-reconstruction.md)
- [Uniqueness of a bounded-degree rational interpolant](uniqueness-at-distinct-nodes.md)

## Expansion

Separate the degree bound for the selected denominator from the existence criterion. The selection uses polynomial nonvanishing, whereas the criterion tests values at every node.

## Sources

- C. D’Andrea, T. Krick and A. Szanto, [*Subresultants, Sylvester sums and the rational interpolation problem*](https://arxiv.org/pdf/1211.6895v3), arXiv:1211.6895v3 (22 March 2014), §3, Theorem 3.1 and its proof, pp. 5–6; its introduction notes the earlier expression in Lascoux’s work. Published in *Journal of Symbolic Computation* 68 (2015), 72–83.
