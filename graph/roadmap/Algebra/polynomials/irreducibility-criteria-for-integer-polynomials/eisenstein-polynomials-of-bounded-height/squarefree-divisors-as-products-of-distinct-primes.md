# Squarefree divisors as products of distinct primes

Let $s$ be a positive integer and let $P$ be the set of primes dividing $s$. The multiset
of products

$$
\left\{\prod_{p\in T}p : T\subseteq P\right\},
$$

with one entry per subset $T$, consists of the positive squarefree divisors of $s$, each
occurring once. A divisor is squarefree if no prime square divides it. The empty product
is $1$, the only entry when $s=1$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  `Mathlib/Data/Nat/Squarefree.lean`, `Nat.divisors_filter_squarefree`.
