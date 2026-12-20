# Adjacent coefficients of a ternary cyclotomic polynomial

Let $2<p<q<r$ be odd primes and set $n=pqr$. The cyclotomic polynomial $\Phi_n(X)\in\mathbb Z[X]$ is the product of $X-\zeta$ over the complex roots of unity $\zeta$ of order exactly $n$. Write $a_n(k)$ for its coefficient of $X^k$, taking $a_n(k)=0$ for $k>\varphi(n)=\deg\Phi_n$.

For every integer $k\ge1$,

$$
|a_n(k)-a_n(k-1)|\le1.
$$

Consequently the finite set $C(n)=\{a_n(k):0\le k\le\varphi(n)\}$ is an integer interval: every integer from $\min C(n)$ to $\max C(n)$ occurs as a coefficient. This set uses the indices through the degree, even though the inequality also applies beyond it.

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md) and [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md), for the prime indices and the degree $\varphi(n)$. Gallot and Moree define $\Phi_n$ by the primitive-root product on p. 1 of arXiv v1.
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md), for the coefficient function on all nonnegative indices; here its values are integers.

## Proof depends on

- [Bézout coefficients are modular inverses](../../../../NumberTheory/congruences/congruences-modular-arithmetic/modular-inverses-from-the-euclidean-algorithm/bezout-coeffs-are-inverses.md), for the inverse of $r$ modulo $pq$ in Kaplan’s formula. The distinct primes give $\gcd(r,pq)=1$.
- Kaplan’s coefficient formula, as recalled by Gallot and Moree in Lemma 1 (v1, p. 3), expresses $a_{pqr}(k)$ using coefficients of $\Phi_{pq}$ at residue classes modulo $pq$, with a cutoff depending on $k$. Their Lemmas 2–3 (p. 4) describe the binary coefficients and the resulting terms.
- In §4 (v1, pp. 7–8), subtracting the formulas for successive indices leaves four terms, equation (7). The residue and cutoff constraints exclude the sign patterns that could give a difference of $2$ or $-2$.

## Expansion

To see why the interval statement follows, follow the coefficient list between an occurrence of its least value and an occurrence of its greatest value, in reverse index order if needed. An integer-valued sequence whose steps have absolute value at most one cannot skip an intervening integer.

## Sources

- Y. Gallot and P. Moree, *Neighboring ternary cyclotomic coefficients differ by at most one*, *Journal of the Ramanujan Mathematical Society* **24** (2009), no. 3, 235–248. Locators for [arXiv:0810.5496v1](https://arxiv.org/pdf/0810.5496v1): notation on p. 1; Theorem 1 and Corollary 1 on p. 2. The authors credit Eli Leher with the earlier bound of four on adjacent differences (p. 2) and Nathan Kaplan with the lemma used in their proof (p. 3).
