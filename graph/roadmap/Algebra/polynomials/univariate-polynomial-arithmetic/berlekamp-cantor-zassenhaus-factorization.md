# Berlekamp and Cantor–Zassenhaus theorems: polynomial-time factorization over finite fields

Univariate polynomials over finite fields can be factored completely into irreducible factors in polynomial time: deterministically in $\mathrm{poly}(d, p, \log q)$ via Berlekamp's algorithm, and in randomized time $\mathrm{poly}(d, \log q)$ (logarithmic in field size) via the Cantor–Zassenhaus algorithm.

**Theorem (Berlekamp, 1967/1970; Cantor and Zassenhaus, 1981).** Let $\mathbb{F}_q$ be a finite field of characteristic $p$ and order $q = p^r$, and let $f \in \mathbb{F}_q[x]$ be a monic polynomial of degree $d \ge 1$.

1. (**Berlekamp**) The complete irreducible factorization of $f$ in $\mathbb{F}_q[x]$ can be computed deterministically in $O(d^3 + d^2 p \log q)$ field operations (polynomial in $d$, $p$, and $\log q$).
2. (**Cantor–Zassenhaus**) The complete irreducible factorization of $f$ in $\mathbb{F}_q[x]$ can be computed by a Las Vegas randomized algorithm in expected time $O(d^2 \log d \log\log d \cdot \log q)$ field operations (polynomial in $d$ and $\log q$).

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Derivative test for an irreducible polynomial](../../../FieldTheory/extensions-and-closure/separable-contraction-of-irreducible-polynomials/inseparable-irreducible-and-zero-derivative.md)

## Proof depends on

- [Polynomial evaluation commutes with the Frobenius power](../../../FieldTheory/finite-fields/aeval-pow-card-eq-pow-card.md)
- [Correctness of modular exponentiation](../../../ComputerScience/algebraic-and-numerical-algorithms/modular-exponentiation/modular-exponentiation-correct.md)

## Expansion

Formalize the three-stage polynomial factorization pipeline over $\mathbb{F}_q[x]$: (1) square-free factorization via $\gcd(f, f')$ and $p$-th roots; (2) distinct-degree factorization isolating products $f_k$ of all monic irreducible factors of degree $k$ using $\gcd(g, x^{q^k} - x)$ via repeated squaring modulo $g$; and (3) equal-degree factorization splitting a product $h = h_1 \cdots h_m$ of $m$ distinct degree-$k$ irreducibles. For Berlekamp, analyze the Frobenius subalgebra $\ker(Q - I) \subseteq \mathbb{F}_q[x]/(h) \cong \mathbb{F}_{q^k}^m$; for Cantor–Zassenhaus (odd $q$), show that for uniform random $a \in \mathbb{F}_q[x]/(h)$, $\gcd(h, a^{(q^k - 1)/2} - 1)$ splits $h$ nontrivially with probability at least $1 - 2^{1-m} \ge 1/2$ by the Chinese Remainder Theorem (and use the trace map $\mathrm{Tr}_{\mathbb{F}_{2^{rk}}/\mathbb{F}_2}(a)$ when $q$ is even).

## Sources

- E. R. Berlekamp, "Factoring polynomials over finite fields", *Bell System Technical Journal* 46(8) (1967), 1853–1859.
- D. G. Cantor and H. Zassenhaus, "A new algorithm for factoring polynomials over finite fields", *Mathematics of Computation* 36(154) (1981), 587–592.
