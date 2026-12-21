# Irreducibility of the negative-parameter Laguerre family over the rationals

Let $n\ge 1$ and $23\le r\le60$ be integers. With the sign convention of Jindal–Laishram–Sarma, write the monic integer polynomial as

$$ P_{n,r}(x)=n!L_n^{(-1-n-r)}(x)=\sum_{j=0}^n\frac{n!}{j!}\binom{n-j+r}{n-j}x^j. $$

Then $P_{n,r}$ is irreducible in $\mathbb Q[x]$.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md), with the displayed coefficients viewed in $\mathbb Q$.
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md), applied to $\mathbb Q[x]$.

## Proof depends on


- [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md), for the prime valuations of coefficients.
- [Legendre's formula with integer summands](../../../../NumberTheory/distribution-of-primes/prime-gaps-short-intervals/breusch-s-theorem-on-primes-between-x-and-9x-8/part-07/legendre-sum9.md), for valuations of factorial ratios.
- In arXiv v1, Definition 3 (p. 3) uses coefficient valuations in reverse exponent order. Lemmas 2.2 and 2.5–2.9 and Corollary 3.2 provide the factor-degree restrictions and finite reduction used in §4.
- [The rightmost Newton slope of a negative-parameter Laguerre polynomial](rightmost-newton-slope.md)

## Expansion

The rightmost-slope formula from Remark 3.3 supplies the coefficient-valuation calculation for the exclusions in §4 of arXiv:1901.01071v1. The remaining proof obligations are:

- Establish the general reverse-exponent Newton polygon, the product rule for its edges, and Filaseta’s factor-degree exclusion criterion (Definition 3 and Lemmas 2.1–2.2, pp. 3–4).
- Derive the finite candidate set $H_r$ (pp. 9–10). Split $n=n_0n_1$ by putting the full prime powers for primes dividing $\binom{n+r}{r}$ in $n_1$ and the others in $n_0$. Use $n_0\mid k$ for a candidate factor degree $1\le k\le n/2$, the bound from Lemma 2.7 for $k\ge2$, the exclusion for $n\le127$, and the prime-power bound and large-prime congruence from Lemma 2.9 and Corollary 3.2.
- Establish the three degree exclusions in Lemmas 3.4–3.6 (pp. 6–8), each of which applies Lemma 2.2. For Lemma 3.4, let $p_n$ be the largest prime at most $n$ and set $k_n=n-p_n$; under $r+k_n<p_n$, exclude $k_n<k\le n/2$, supplying Bertrand’s postulate for the step $p_n>n/2$ on p. 7. For Lemma 3.5, let $\ell_n$ be the least integer in $[1,k_n]$ such that some prime $p>k_n$ divides $n-\ell_n$ but not $\binom{n+r}{r}$; exclude $\ell_n<k\le k_n$. For Lemma 3.6, establish the test for degree $i$ using a prime dividing $\prod_{t=0}^{i-1}(n-t)\prod_{t=1}^{i}(r+t)$, accounting for both the zero-valuation and positive-valuation cases for $\binom{n+r}{r}$.
- Verify the finite sieve (p. 10): check the prime hypotheses defining the bounds $k_n$ and $\ell_n$ on $H_r$, verify $\ell_n\le3$, and apply the prescribed-degree test for $i=1,2,3$ on $H_{i,r}=\{n\in H_r:\ell_n\ge i\}$. This leaves the 25 pairs listed as $T$ on p. 10, with only degree one still to exclude.
- For the 23 pairs in $T\setminus\{(216,29),(4320,55)\}$, show that the rightmost slope at $p=3$ is less than $1$, using the digit-sum bound for $j\ge8$ and exact coefficient valuations for $1\le j<8$. Apply Lemma 2.2 to exclude degree one (p. 10).
- For $(216,29)$ and $(4320,55)$, use the Newton-polygon product rule to restrict the valuations of a putative positive integer $a$ with $x+a$ a factor. Check the integral slopes at $p=2,3,5,7$ and exclude primes $p>7$ as divisors of $a$. Verify the nonvanishing evaluations at $-30$ and $-1470$ for $(216,29)$ and at $-7875$ for $(4320,55)$ (pp. 10–13).

## Related results

- [Reducible degrees for diagonal Laguerre polynomials](https://github.com/facebookresearch/atlas-lean/blob/8d8b2c17782d63f33867d5887e1bff1b8445fa0d/graph/roadmap/Algebra/orthogonal-polynomials/diagonal-laguerre-polynomials/reducible-degrees.md) treats the different choice of parameter $+n$.

## Sources

- Ankita Jindal, Shanta Laishram and Ritumoni Sarma, [*Irreducibility and Galois groups of generalized Laguerre polynomials $L_n^{(-1-n-r)}(x)$*](https://doi.org/10.1016/j.jnt.2017.08.003), *Journal of Number Theory* **183** (2018), 388–406. Locators in the authors’ [arXiv:1901.01071v1](https://arxiv.org/pdf/1901.01071v1): normalizations on pp. 1–2; Theorem 1.1(i) on p. 2.
