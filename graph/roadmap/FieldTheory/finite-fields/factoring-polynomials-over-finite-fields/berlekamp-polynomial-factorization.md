# Berlekamp's theorem: deterministic polynomial-time factorization over finite fields of small characteristic

Nonzero univariate polynomials over finite fields can be factored completely into a constant and monic irreducible factors deterministically in time polynomial in the degree, the field characteristic, and $\log q$.

**Theorem (Berlekamp, 1967, 1970).** Let $\mathbb{F}_q$ be a finite field of characteristic $p$ and order $q = p^r$, and let $f \in \mathbb{F}_q[x]$ be a monic polynomial of degree $d \ge 1$. Then the complete factorization of $f$ into monic irreducible factors in $\mathbb{F}_q[x]$ can be computed deterministically in time polynomial in $d$, $p$, and $\log q$.

## Depends on

- [The Galois field with pⁿ elements](../finite-field-existence.md)

## Proof depends on

- [Derivative test for an irreducible polynomial](../../extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/inseparable-irreducible-and-zero-derivative.md)
- [Polynomial evaluation commutes with the Frobenius power](../polynomials-over-finite-fields/aeval-pow-card-eq-pow-card.md)

## Expansion

Formalize Berlekamp's deterministic factorization pipeline in $\mathbb{F}_q[x]$: (1) square-free factorization via $\gcd(f, f')$ ([Derivative test for an irreducible polynomial](../../extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/inseparable-irreducible-and-zero-derivative.md)) and $p$-th roots; (2) construction of the Berlekamp matrix $Q$ representing the $q$-power Frobenius map $a \mapsto a^q \bmod h$ ([Polynomial evaluation commutes with the Frobenius power](../polynomials-over-finite-fields/aeval-pow-card-eq-pow-card.md)) on the quotient algebra $A = \mathbb{F}_q[x]/(h)$ via repeated squaring in $\mathbb{F}_q[x]/(h)$; (3) computation of a basis of the Berlekamp subalgebra $\ker(Q - I) \cong \mathbb{F}_q^m$ (where $m$ is the number of distinct irreducible factors of $h$) via Gaussian elimination; and (4) deterministic splitting of $h$ via Berlekamp's 1967 algorithm (for small $q$: $\gcd(h, v - s)$ over $s \in \mathbb{F}_q$) and Berlekamp's 1970 trace-based reduction from $\mathbb{F}_{p^r}$ to $\mathbb{F}_p$ (achieving deterministic complexity polynomial in $d$, $p$, and $\log q$).

## Sources

- E. R. Berlekamp, "Factoring polynomials over finite fields", *Bell System Technical Journal* 46(8) (1967), 1853–1859.
- E. R. Berlekamp, "Factoring polynomials over large finite fields", *Mathematics of Computation* 24(111) (1970), 713–735.
- J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University Press, 2013, Chapter 14.
