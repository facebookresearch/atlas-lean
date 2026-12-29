# Square-root bound for increments weighted by previous totals

Let $n$ be a positive integer and $z_1,\ldots,z_n$ real numbers. For $0\le j\le n$ set

$$
Z_j=\max\left\{1,\sum_{i=1}^j z_i\right\},
$$

so $Z_0=1$. Suppose each increment satisfies $0\le z_k\le Z_{k-1}$ for $1\le k\le n$. Then

$$
\sum_{k=1}^n \frac{z_k}{\sqrt{Z_{k-1}}}\le (\sqrt{2}+1)\sqrt{Z_n}.
$$

The denominator uses the total **before** the increment. The lower cutoff of one applies also to the final total, including when all increments vanish.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Jaksch, R. Ortner and P. Auer, [Near-optimal Regret Bounds for Reinforcement Learning](https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf), *Journal of Machine Learning Research* 11 (2010), 1563–1600: Appendix C.3, Lemma 19 (p. 1594); Section 4.3.3, between (19) and (20) (p. 1578).
