# Inverse batch sizes of modified Monotonic Value Propagation sum to at most $2SAH\log_2 K$

Run [modified Monotonic Value Propagation](modified-monotonic-value-propagation.md) for $K \ge 2$ episodes, $K$ a power of $2$, and let $N^k_h(s, a)$ be the size of the latest closed batch of $(s, a, h)$ before episode $k$, and $1$ if $(s, a, h)$ has not been visited before episode $k$. Then for every realization, with $(s_h^k, a_h^k)$ the state-action pair at step $h$ of episode $k$,

$$
\sum_{k=1}^{K} \sum_{h=1}^{H} \frac{1}{\max\{N^k_h(s^k_h, a^k_h), 1\}} \le 2SAH \log_2 K.
$$

## Depends on

- [Modified Monotonic Value Propagation](modified-monotonic-value-propagation.md)

## Proof depends on

None.

## Proof outline

For each triple $(s, a, h)$, its first two visits contribute $1$ each. For $j \ge 1$, a later visit made after $c$ earlier visits with $2^j \le c < 2^{j+1}$ finds a latest batch of size $2^{j-1}$, and there are at most $2^j$ such visits, contributing at most $2$ in total. Since $(s, a, h)$ is visited at most once per episode, $c \le K - 1$, so only $j \le \log_2 K - 1$ occurs, and the triple contributes at most $2 + 2(\log_2 K - 1) = 2\log_2 K$.

## Remarks

The source's claims beyond the statement above. Lemma 20 of the source is stated with no restriction on $K$: "It holds that $\sum_{k=1}^{K} \sum_{h=1}^{H} \frac{1}{\max\{N_h^k(s_h^k, a_h^k), 1\}} \le 2SAH \log_2 K$" (Lemma 20, (50)), with the proof that "each $(s, a, h)$ is associated with at most $\log_2 K$ epochs" (proof of Lemma 20, after (51)).

## Sources

- Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, "Settling the Sample Complexity of Online Reinforcement Learning", *Journal of the ACM* (2025), doi:10.1145/3733592, read in the accepted version arXiv:2307.13586v4, numbering of v4, Lemma 20 with the bound (50) and its proof (51) (Appendix A). [arXiv](https://arxiv.org/abs/2307.13586v4)
