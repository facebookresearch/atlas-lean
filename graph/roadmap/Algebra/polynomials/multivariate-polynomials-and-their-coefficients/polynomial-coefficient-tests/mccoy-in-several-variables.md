# A scalar annihilator for a polynomial zero divisor in several variables

Let $R$ be a commutative ring with identity and $P=R[X_1,\ldots,X_r]$. Suppose $f\in P$ has a nonzero polynomial annihilator: there is some $g\ne0$ in $P$ with $fg=0$. There exists $c\in R$ with $c\ne0$ for which $cf=0$ in $P$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../rings-and-fields/commutative-ring-with-identity.md)
- [Multivariate polynomials over a commutative semiring](polynomials-with-an-arbitrary-variable-set.md)

## Proof depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Polynomial and scalar annihilators in one variable](mccoy-in-one-variable.md)

## Expansion

- Prove that if $d$ is larger than every exponent of every $X_i$ occurring in $f$ or $g$, the $R$-algebra map $\varphi:P\to R[Y]$ with $\varphi(X_i)=Y^{d^{i-1}}$ sends distinct monomials of $f$ to distinct monomials of $\varphi(f)$, and likewise for $g$ (Altman and Kleiman, 2013, solution of Exercise (3.37)(3′), p. 172).
- Prove that, for such $d$, $\varphi(f)$ has the same coefficients as $f$ and $\varphi(g)$ the same coefficients as $g$ (Altman and Kleiman, 2013, solution of Exercise (3.37)(3′), p. 172).

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), edition of 1 September 2013, Exercise (3.37), p. 15; solution (3′), p. 172 (reduction to the one-variable scalar-annihilator theorem).
