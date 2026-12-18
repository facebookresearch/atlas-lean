# Cantor–Zassenhaus theorem: randomized polynomial-time factorization over arbitrary finite fields

Univariate polynomials over any finite field $\mathbb{F}_q$ can be factored completely into irreducible factors in expected polynomial time in the degree and $\log q$ (eliminating dependence on the characteristic $p$).

**Theorem (Cantor and Zassenhaus, 1981).** Let $\mathbb{F}_q$ be a finite field of order $q = p^r$, and let $f \in \mathbb{F}_q[x]$ be a monic polynomial of degree $d \ge 1$. Then the complete factorization of $f$ into monic irreducible factors in $\mathbb{F}_q[x]$ can be computed by a Las Vegas randomized algorithm in expected time polynomial in $d$ and $\log q$.

## Depends on

- [The Galois field with pⁿ elements](../finite-field-existence.md)

## Proof depends on

- [Derivative test for an irreducible polynomial](../../extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/inseparable-irreducible-and-zero-derivative.md)
- [Polynomial evaluation commutes with the Frobenius power](../polynomials-over-finite-fields/aeval-pow-card-eq-pow-card.md)

## Expansion

Formalize the three-stage Cantor–Zassenhaus pipeline in $\mathbb{F}_q[x]$: (1) square-free factorization via $\gcd(f, f')$ ([Derivative test for an irreducible polynomial](../../extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/inseparable-irreducible-and-zero-derivative.md)); (2) distinct-degree factorization isolating products $f_k$ of all monic irreducible factors of degree $k$ using $\gcd(g, x^{q^k} - x)$ via repeated squaring in $\mathbb{F}_q[x]/(g)$ ([Polynomial evaluation commutes with the Frobenius power](../polynomials-over-finite-fields/aeval-pow-card-eq-pow-card.md)); and (3) equal-degree factorization splitting a product $h = h_1 \cdots h_m$ of $m \ge 2$ distinct degree-$k$ irreducibles: for odd $q$, draw $a \in \mathbb{F}_q[x]/(h)$ uniformly at random, first return $\gcd(a, h)$ if it is a nontrivial factor of $h$, and otherwise compute $\gcd(h, a^{(q^k - 1)/2} - 1)$—conditioned on $a \in (\mathbb{F}_q[x]/(h))^{\times} \cong (\mathbb{F}_{q^k}^{\times})^m$ by the Chinese Remainder Theorem, each coordinate of $a^{(q^k - 1)/2}$ is independently $\pm 1$ with probability $1/2$, so $\gcd(h, a^{(q^k-1)/2} - 1)$ splits $h$ nontrivially with probability $1 - 2^{1-m} \ge 1/2$ (and when $q = 2^r$ is even, use the trace polynomial $\sum_{j=0}^{kr-1} a^{2^j}$ identically).

## Sources

- D. G. Cantor and H. Zassenhaus, "A new algorithm for factoring polynomials over finite fields", *Mathematics of Computation* 36(154) (1981), 587–592.
- J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University Press, 2013, Chapter 14.
