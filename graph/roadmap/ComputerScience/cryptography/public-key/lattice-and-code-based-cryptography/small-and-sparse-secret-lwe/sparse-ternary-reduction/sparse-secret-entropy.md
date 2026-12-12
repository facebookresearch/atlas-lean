# Min-entropy of a fixed-weight ternary secret

Let $1\le k\le n$ be integers and let $z$ be uniform on $S_{n,k}$, the set of integer vectors in $\{-1,0,1\}^n$ with exactly $k$ nonzero coordinates. Its min-entropy in bits is

$$
H_\infty(z)=\log_2\!\left(\binom nk 2^k\right)\ \ge\ k\log_2(n/k).
$$

## Proof sketch

Choose the support, then a sign for each supported coordinate. All $\binom nk 2^k$ outcomes have the same probability, and $\binom nk\ge(n/k)^k$.

## Depends on

- [Fixed Weight Secrets](../fixed-weight-secrets.md)
- [Guessing probability, min-entropy and collision probability](../../../../randomness-extraction/guessing-probability-min-entropy-and-collision.md)

## Proof depends on

- [Lower bound for a binomial coefficient](../../../../../../Combinatorics/binomial-coefficients/binomial-sums/bounds-on-partial-sums-of-binomial-coefficients/div-pow-le-choose.md)

## Sources

- A. Gupte, N. Vafa and V. Vaikuntanathan, “Continuous LWE is as Hard as LWE & Applications to Learning Gaussian Mixtures,” [FOCS 2022](https://doi.org/10.1109/FOCS54457.2022.00112); numbering from the [full version, arXiv:2204.02550v3](https://arxiv.org/abs/2204.02550v3), §3, Definition 2, and §4, Definition 10 and Lemma 10.
