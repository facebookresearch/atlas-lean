# The two residue coordinates determine the cutoff weight

Let $2<p<q<r$ be primes, $k\ge 0$ an integer and $0\le i<pq$ an integer. Let $u$ be the least nonnegative residue of $p^{-1}i$ modulo $q$, and $v$ that of $q^{-1}i$ modulo $p$. Define $w=pu+qv$ and take the nonnegative integers $\rho,\sigma$ with $(\rho+1)p+(\sigma+1)q=pq+1$.

The cutoff weight $b_k(i)$, the coefficient of $X^i$ in $\Phi_{pq}$ if $ri\le k$ and zero otherwise, satisfies

$$
b_k(i)=\begin{cases}
 1 & u\le\rho,\ v\le\sigma,\ rw\le k,\\
-1 & u>\rho,\ v>\sigma,\ r(w-pq)\le k,\\
 0 & \text{otherwise}.
\end{cases}
$$

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Residues and cutoff weights in Kaplan's formula](kaplan-cutoff.md)
- [Modular inverses from Bézout coefficients](../../../../NumberTheory/congruences/congruences-modular-arithmetic/modular-inverses-from-the-euclidean-algorithm/bezout-coeffs-are-inverses.md)

## Proof depends on

- [Binary cyclotomic coefficients for two distinct odd primes](binary-coefficient-formula.md)

## Sources

- Y. Gallot and P. Moree, [*Neighboring ternary cyclotomic coefficients differ by at most one*](https://arxiv.org/pdf/0810.5496v1), *Journal of the Ramanujan Mathematical Society* **24** (2009), 235–248. Locations in arXiv:0810.5496v1: §3, the evaluation of the cutoff weights between Lemmas 2 and 3, p. 4.
