# Short elements are invertible in partially splitting cyclotomic rings

Let $d\ge\kappa>1$ be powers of two and $q$ a prime with $q\equiv 2\kappa+1\pmod{4\kappa}$. For an element $y$ of the quotient ring, let $\|y\|_\infty$ be the maximum absolute value of its degree-$<d$ representative's coefficients, taken in the integer interval $[-(q-1)/2,(q-1)/2]$. The polynomial $X^{d}+1$ factors modulo $q$ into exactly $\kappa$ irreducible polynomials of degree $d/\kappa$, and every nonzero $y\in\mathbb{Z}_q[X]/(X^{d}+1)$ with $\|y\|_\infty< q^{1/\kappa}/\sqrt{\kappa}$ is invertible. A finite set $\mathcal C$ in this ring is a [strong sampling set](short-challenge-sets.md) if each nonzero element of $\mathcal C-\mathcal C$ has norm less than $q^{1/\kappa}/\sqrt{\kappa}$.

## Proof sketch

The congruence condition makes $X^{d}+1$ split into $\kappa$ factors $X^{d/\kappa}-\zeta$ over $\mathbb{Z}_q$. If $y$ is not invertible, it vanishes modulo some factor, i.e., lies in an ideal of index $q^{d/\kappa}$; such a nonzero element has a large norm by an argument relating the ideal to a lattice of determinant $q^{d/\kappa}$ and using the norm structure of the factors, contradicting the bound.

## Depends on

- [Strong sampling sets of short challenges in power-of-two cyclotomic rings](short-challenge-sets.md)

## Sources

- V. Lyubashevsky and G. Seiler, "Short, Invertible Elements in Partially Splitting Cyclotomic Rings and Applications to Lattice-Based Zero-Knowledge Proofs", EUROCRYPT 2018, pp. 204-224, <https://doi.org/10.1007/978-3-319-78381-9_8>: Corollary 1.2 and the application immediately after it in Section 1.2, Section 2.4 for the norm, and Section 3.3 for short challenge differences.
