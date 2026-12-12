# Probability of a nonprimitive uniform vector modulo an integer

Let $q\ge1$ and $d\ge1$ be integers. For a uniform column $w\in(\mathbb Z/q\mathbb Z)^d$, the probability that $\gcd(q,w_1,\ldots,w_d)\ne1$ is at most $2^{-d}\log_2 q$. The gcd with $q$ is independent of the integer representatives of the coordinates.

## Proof sketch

A prime divisor $p$ of $q$ divides every coordinate with probability $p^{-d}$. Sum over the distinct prime divisors of $q$; each is at least two, and there are at most $\log_2 q$ of them.

## Depends on

None.

## Proof depends on

- [Countable subadditivity of a measure](../../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Sources

- A. Gupte, N. Vafa and V. Vaikuntanathan, “Continuous LWE is as Hard as LWE & Applications to Learning Gaussian Mixtures,” [FOCS 2022](https://doi.org/10.1109/FOCS54457.2022.00112); numbering from the [full version, arXiv:2204.02550v3](https://arxiv.org/abs/2204.02550v3), §3.1, Lemma 7.
- D. Micciancio, [“On the Hardness of Learning With Errors with Binary Secrets,”](https://doi.org/10.4086/toc.2018.v014a013) *Theory of Computing* 14(13), 2018, §2.1, proof of Lemma 2.2 (the quantitative prime-divisor bound).
