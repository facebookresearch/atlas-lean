# The fixed quartic pair at an admissible prime power

**Lemma (Schütt and Schweizer, Example 2.2, pp. 4–5).** Let $p>3$ be prime, let $\mathbb F_p=\mathbb Z/p\mathbb Z$, and let $t$ be an indeterminate. Let $q$ be a power of $p$ with $q\equiv 1\pmod 6$. Write $q=6\lambda+1$ with $\lambda$ a nonnegative integer, and set $M=2\lambda+1$. The polynomials $f=(t^2-1)^M$ and $g=t^q(t^2-1)$ in $\mathbb F_p[t]$ satisfy

$$
\deg f=2M,\qquad \deg g=q+2=3M,\qquad f^3-g^2=-(t^2-1)^2.
$$

## Depends on

- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md) gives the coefficient field for $n=1$.
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md) gives the ambient ring and polynomial degrees.

## Proof depends on

- [The quartic seed identity for a cube and a square](quartic-seed-identity.md) is the starting equation in Example 2.2. Raise it to the $q$th power using Frobenius. With $h=t^2-1$, dividing the resulting cube and square bases by $h^{4\lambda}$ and $h^{6\lambda}$, respectively, cancels the same factor $h^{12\lambda}$ from the equation. The bases become $h^{2\lambda+1}$ and $t^qh$, and the right-hand side becomes $-h^2$ because $q$ is odd and $2q-12\lambda=2$.

## Sources

- Matthias Schütt and Andreas Schweizer, [*On Davenport–Stothers inequalities and elliptic surfaces in positive characteristic*](https://doi.org/10.1093/qmath/ham048), *Q. J. Math.* **59** (2008), no. 4, 499–522. [arXiv:math/0608427v3](https://arxiv.org/pdf/math/0608427v3), Example 2.2, pp. 4–5, prime-power construction and the formula for $M$.
