# Binary cyclotomic coefficients for two distinct odd primes

Let $2<p<q$ be primes. Take the unique nonnegative integers $\rho,\sigma$ satisfying

$$
(\rho+1)p+(\sigma+1)q=pq+1.
$$

For an integer $0\le i<pq$, define $u$ and $v$ by

$$
0\le u<q,\quad pu\equiv i\pmod q,\qquad
0\le v<p,\quad qv\equiv i\pmod p.
$$

Put $w=pu+qv$. Then $i$ is either $w$ or $w-pq$. The coefficient $a_{pq}(i)$ of $X^i$ in the cyclotomic polynomial $\Phi_{pq}(X)$, zero above the degree, is

$$
a_{pq}(i)=\begin{cases}
 1 & i=w,\ u\le\rho,\ v\le\sigma,\\
-1 & i=w-pq,\ u>\rho,\ v>\sigma,\\
 0 & \text{otherwise}.
\end{cases}
$$

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Polynomial coefficients](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Cyclotomic polynomial via primitive roots over the complex numbers](../../../../FieldTheory/galois-theory/cyclotomic-and-kummer-extensions/cyclotomic-polynomial.md)
- [Degree and integrality of the cyclotomic polynomial](../../../../FieldTheory/galois-theory/cyclotomic-and-kummer-extensions/cyclotomic-polynomial-monic-integer-coefficients.md)
- [Modular inverses from Bézout coefficients](../../../../NumberTheory/congruences/congruences-modular-arithmetic/modular-inverses-from-the-euclidean-algorithm/bezout-coeffs-are-inverses.md)

## Proof depends on

- [Modular inverse pair sum](../../../../NumberTheory/not-yet-classified/mul-add-mul-eq-one-add-mul-of-modular-in.md)

## Sources

- Y. Gallot and P. Moree, [*Neighboring ternary cyclotomic coefficients differ by at most one*](https://arxiv.org/pdf/0810.5496v1), *Journal of the Ramanujan Mathematical Society* **24** (2009), 235–248. Locations in arXiv:0810.5496v1: §1, p. 1, and §3, Lemma 2, p. 4.
