# Blum–Micali pseudorandom generator from the discrete logarithm

Blum and Micali constructed the first cryptographically strong pseudorandom generator: assuming discrete logarithms are hard, iterating modular exponentiation and outputting a hard-core bit of each exponent yields bits indistinguishable from random.

**Theorem (Blum–Micali, 1984).** For security parameter $n$, let $(p, g)$ be sampled by a probabilistic polynomial-time algorithm that outputs an $n$-bit prime $p$ and a generator $g$ of the cyclic group $\mathbb{Z}_p^*$ of order $p - 1$. Let $D_p = \{1, 2, \dots, p-1\}$, viewed as a set of exponent representatives modulo $p - 1$, so that $f_{p,g}(x) = g^x \bmod p$ is a permutation of $D_p$, and let $B_p(x) = 1$ if $x \le (p-1)/2$ and $B_p(x) = 0$ otherwise. Assume that for $(p, g)$ from the sampler and $x$ uniform in $D_p$, no probabilistic polynomial-time algorithm computes $x$ from $(p, g, g^x \bmod p)$ with non-negligible probability. (a) Then $B_p$ is a hard-core predicate of $f_{p,g}$: no probabilistic polynomial-time algorithm predicts $B_p(x)$ from $(p, g, g^x \bmod p)$ with probability $1/2 + 1/q(n)$ for a polynomial $q$ and infinitely many $n$. (b) For every polynomial $m(n)$, let $x_0$ be uniform in $D_p$, $x_{i+1} = f_{p,g}(x_i)$, and $G(p, g, x_0) = (B_p(x_0), B_p(x_1), \dots, B_p(x_{m-1}))$. Then, given $(p, g)$, the distribution of $G(p, g, x_0)$ is computationally indistinguishable from the uniform distribution on $\{0,1\}^m$.

## Expansion

For (a), the square roots of $g^{2k}$ are $g^k$ and $g^{k + (p-1)/2}$, and $B_p$ tells which one has the smaller exponent; quadratic residuosity of $g^x$ reveals the least significant bit of $x$, and a predictor for $B_p$, amplified by random self-reduction, lets one strip off exponent bits one at a time by taking the correct square root, recovering $x$. For (b), consider the reversed sequence $B_p(x_{m-1}), \dots, B_p(x_0)$: any bit $B_p(x_j)$ is preceded only by bits of $x_{j+1}, \dots, x_{m-1}$, all computable from $x_{j+1} = g^{x_j}$, so predicting it from its predecessors means predicting $B_p(x_j)$ from $g^{x_j}$, which (a) rules out; since $x_j$ is uniform in $D_p$ for each $j$, the reversed sequence passes all next-bit tests, hence is pseudorandom by Yao's theorem, and reversing the order of a pseudorandom sequence preserves pseudorandomness.

Key unstated prerequisites needed before this node is ready for formalization:

- The discrete-logarithm assumption for a specified ensemble of primes and generators of $\mathbb{Z}_p^*$.
- Hard-core predicates, random self-reducibility and modular square roots.
- Next-bit unpredictability, Yao's equivalence with pseudorandomness, and invariance under reversal of the output order.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Blum and S. Micali, "How to Generate Cryptographically Strong Sequences of Pseudorandom Bits", SIAM J. Comput. 13(4) (1984), 850–864, [https://doi.org/10.1137/0213053](https://doi.org/10.1137/0213053) (the hard-core predicate theorem for discrete exponentiation and the construction of the generator).
