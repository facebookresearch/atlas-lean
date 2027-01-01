# Column space of the monomial Bézout matrix

Let $P,Q$ be nonzero polynomials over a field $K$ of characteristic zero, with $\deg P=n\ge1$ and $\deg Q\le n$. Put $g=\gcd(P,Q)$, chosen monic. Identify each column $(v_i)_{0\le i<n}$ with $\sum_{i=0}^{n-1}v_i t^i$. In the basis $1,t,\ldots,t^{n-1}$ the column space of the Bézout matrix satisfies

$$
\operatorname{im} B(P,Q)=\{f\in K[t]_{<n}:g\mid f\}.
$$

In particular the columns span the whole space when $g=1$.

## Depends on

- [Field](../../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Bézout matrix of two polynomials in a chosen basis](definition.md)
- The monic greatest common divisor of two nonzero polynomials is the monic common divisor divisible by every common divisor.
- [Submodule](../../../../modules/submodule.md)
- The column space is the linear span of the columns.

## Proof depends on

- [The greatest common divisor generates the two-element ideal](../../../../../RingTheory/factorization-domains/euclidean-domains/gcd-generates-pair.md)
- Division with remainder identifies $K[t]/(P)$ as a vector space with polynomials of degree below $n$. The image of multiplication by $Q$ in the quotient is the ideal of the class of $Q$.
- For $i\ge1$ the quotient of $t^i-x^i$ by $t-x$ is $\sum_{j=0}^{i-1}t^{i-1-j}x^j$. Polynomials of distinct degrees $0,\ldots,n-1$ form a basis of $K[t]_{<n}$.

## Expansion

Check the numerator sign and monomial order. Reduce the Cayley quotient modulo $P(t)$ by comparing it with $Q(t)$ times the quotient for $(P,1)$. Compare coefficients of $x$ only after making the difference a polynomial multiple of $P(t)$.

## Sources

- Gema María Díaz-Toca and Mario Fioravanti, *The null space of the Bezout matrix in any basis and gcd’s*, arXiv:1402.4952v1, for the Bézout matrix setting. The column space description follows by polynomial division.
