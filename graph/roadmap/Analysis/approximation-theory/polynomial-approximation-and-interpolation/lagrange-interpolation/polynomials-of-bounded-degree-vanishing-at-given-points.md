# Polynomials of degree at most $d$ vanishing at $m$ distinct points form a space of dimension $\max(d+1-m,0)$

Let $K$ be a field, $d\ge-1$ an integer and $S\subseteq K$ a set. Use the convention $\deg0=-\infty$. Let $V_d(S)$ be the space of polynomials $p\in K[t]$ with $\deg p\le d$ (only $p=0$ when $d=-1$) and $p(s)=0$ for every $s\in S$. If $S$ is finite with $m$ elements, then

$$\dim_KV_d(S)=\max(d+1-m,\,0),$$

and $V_d(S)=\{q\prod_{s\in S}(t-s):\deg q\le d-m\}$, which is $\{0\}$ when $m\ge d+1$ (only $q=0$ when $d-m<0$). If $S$ is infinite, then $V_d(S)=\{0\}$.

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- The Lean declaration `MathlibExt.InformationTheory.PolynomialJetSampling.rank_and_range`: the rank of finite jet sampling of polynomials of degree below a cutoff at distinct points of a field (plain text).
- The Lean declaration `MathlibExt.InformationTheory.PolynomialJetSampling.same_table_iff`: two polynomials have equal finite jet tables at distinct points exactly when the full modulus $\prod_i(t-x_i)^{m_i}$ divides their difference (plain text).
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md): the dimension of a kernel.
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md): the root bound for nonzero polynomials.

## Expansion

- Formalize the corollary of the jet sampling results with unit multiplicities, and the infinite-set case.

## Sources

- The result is derived here.
