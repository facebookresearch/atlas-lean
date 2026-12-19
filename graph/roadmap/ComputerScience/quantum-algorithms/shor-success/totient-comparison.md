# Totient ratios between consecutive primorials

Let $p_i$ denote the $i$-th prime in increasing order, starting with $p_1=2$, and
put $P_k=\prod_{i=1}^k p_i$. Let $k\ge 1$ and $r$ be integers with $P_k<r<P_{k+1}$.
Write $q_1<\cdots<q_j$ for the distinct prime divisors of $r$ and $\varphi$ for Euler's
totient function. Then $j\le k$ and

$$
\frac{r}{\varphi(r)}
 = \prod_{i=1}^j \frac{q_i}{q_i-1}
 \le \prod_{i=1}^j \frac{p_i}{p_i-1}
 = \frac{P_j}{\varphi(P_j)}
 \le \frac{P_k}{\varphi(P_k)}.
$$

## Depends on

- [Product of the first k primes](../../../NumberTheory/arithmetic-functions/divisor-totient-functions/gcd-sums-and-unitary-divisors/gaps-between-reduced-residues/first-primes-product.md)
- [Euler's totient function](../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-totient.md)

## Proof depends on

- Euler's product formula for the totient function (`Nat.totient_eq_mul_prod_factors`).

## Sources

- J.-L. Nicolas, *Quelques inégalités effectives entre des fonctions arithmétiques usuelles*,
  [arXiv:0803.1109v1](https://arxiv.org/pdf/0803.1109v1), §2.1, p. 3, the count of prime
  divisors and equation (11) in the proof of Lemma 1.
  Journal edition: Functiones et Approximatio Commentarii Mathematici 39 (2008), 315–334 (not read; unverified).
- The mathlib Community, *mathlib4*, [Euler's product formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Totient.lean#L312-L322), `Nat.totient_eq_mul_prod_factors`.
