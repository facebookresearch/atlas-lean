# The coefficient denominator of a power sum along an arithmetic progression

Fix integers $n,m\ge 1$ and $r\ge 0$. Let $P^{(n)}_{m,r}\in\mathbb Q[X]$ be the polynomial whose value at each positive integer $x$ is

$$
P^{(n)}_{m,r}(x)=\sum_{k=0}^{x-1}(mk+r)^n.
$$

Thus $P^{(n)}_{1,0}$ is the ordinary power-sum polynomial and $P^{(n)}_{m,0}=m^nP^{(n)}_{1,0}$. For $f\in\mathbb Q[X]$, write $\operatorname{den}(f)$ for the least positive integer $d$ for which $df\in\mathbb Z[X]$. This clears the coefficients of the polynomial, not just the denominator of a value at one argument.

Let the Bernoulli numbers $B_k$ be given by $t/(e^t-1)=\sum_{k\ge0}B_kt^k/k!$, so $B_1=-1/2$. Use the ordinary Bernoulli polynomials $B_j(X)=\sum_{k=0}^j\binom jk B_k X^{j-k}$. For $j\ge1$ put $D_j=\operatorname{den}(B_j(X)-B_j(0))$: the constant term is removed before taking this denominator.

**Kellner–Sondow, Theorem 2.** The exact coefficient denominator is

$$
\operatorname{den}(P^{(n)}_{m,r})=
\frac{n+1}{\gcd(n+1,m^n)}\cdot
\frac{D_{n+1}}{\gcd(D_{n+1},m)}.
$$

It divides $\operatorname{den}(P^{(n)}_{1,0})$ and is independent of $r$. Moreover, for any integers $r_1,r_2\ge 0$,

$$
P^{(n)}_{m,r_1}-P^{(n)}_{m,r_2}\in\mathbb Z[X].
$$

There is no coprimality condition between the step and the shift.

## Depends on

- [Denominator of a rational polynomial](../polynomial-denominator.md) defines $\operatorname{den}(f)$, the coefficient denominator used on both sides of the formula.

## Proof depends on

- Formula (2) expresses the sum as $m^n/(n+1)$ times $B_{n+1}(X+r/m)-B_{n+1}(r/m)$, so it gives the polynomial in the statement without requiring $m$ and $r$ to be coprime.
- Equations (20)–(22) separate $(n+1)P^{(n)}_{m,r}$ into the unshifted Bernoulli term and an integer polynomial, whose addition does not change a coefficient denominator.
- Lemma 4 shows that even after division by $n+1$ the shift correction has integer coefficients, yielding (27) for $r>0$, with zero correction at $r=0$.
- Theorem 1, recalled from the authors’ earlier work, gives $\operatorname{den}(P^{(n)}_{1,0})=(n+1)D_{n+1}$ and the squarefreeness of $D_{n+1}$.
- [Product formula for the denominator of $B_n(x) - B_n$](../../../../NumberTheory/special-numbers/bernoulli-numbers/denominators-of-bernoulli-polynomials/bernoulli-diff-denominator-eq-polynomial.md) writes $D_{n+1}$ as a product of distinct primes, so $D_{n+1}$ is squarefree, which Lemma 2 and the last step after (30) use.
- [Coefficient denominators divide the denominator of a polynomial](../coeff-den-dvd-polynomial-denominator.md) relates the common denominator to the coefficients; [Denominator one characterizes integer polynomials](../polynomial-denominator-eq-one-iff.md) gives the coefficient test for the difference of the two shifted polynomials.
- After the small cases treated separately on p. 11, (30) permits the prime factors of $m^n$ to cancel in the two displayed gcds, using [Denominator after natural scaling](../polynomial-denominator-nat-cast-mul.md) on $P^{(n)}_{m,0}=m^nP^{(n)}_{1,0}$.

## Expansion

Compare each shift with the zero shift at the level of coefficients and track separately the two gcds in the denominator formula.

## Related results

- The Bernoulli polynomials use the same expansion and $B_1$ convention as in [Faulhaber-type summation formula for Bernoulli polynomials](../../../../NumberTheory/special-numbers/bernoulli-numbers/faulhaber-bernoulli-polynomial-sum.md); the sum here is of powers along a progression rather than of translates of a Bernoulli polynomial.

## Sources

- Bernd C. Kellner and Jonathan Sondow, *The denominators of power sums of arithmetic progressions*, Integers **18** (2018), paper A95; Zenodo archive DOI `10.5281/zenodo.10682734` (Zbl 1423.11029). Locators in [arXiv:1705.05331v3](https://arxiv.org/abs/1705.05331v3): (1)–(2) on p. 1, (3)–(4) and the recalled Theorem 1 on p. 2, Theorem 2 and (7) on p. 3, (20)–(22) on p. 9, Lemma 4 on pp. 10–11, and the proof of Theorem 2 including (27)–(30) on p. 11.
