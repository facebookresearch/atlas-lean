# Indegree and outdegree bounds in large production networks

Let $(\alpha_{ij})_{i, j \ge 1}$ be nonnegative exponents with $\sum_{j \ge 1} \alpha_{ij} \le \theta$ for every $i$, for some $\theta \le 1$. Suppose that, for every $j$, the average exogenous outdegree

$$\bar\alpha_j = \lim_{n \to \infty} \frac{1}{n} \sum_{i \le n} \alpha_{ij}$$

exists (*Assumption 5′*, beyond Assumption 5).

For each $n$, let $S(n) = (S_1(n), \dots, S_n(n))$ be any network on $\{1, \dots, n\}$, for instance the equilibrium network of the $n$-industry economy. Write $\alpha_{ij}(S(n)) = \alpha_{ij}$ if $j \in S_i(n)$ and $0$ otherwise. The (normalized) indegrees and outdegrees are

$$I_i(n) = \frac{1}{n} \sum_{j \le n} \alpha_{ij}(S(n)), \qquad O_j(n) = \frac{1}{n} \sum_{i \le n} \alpha_{ij}(S(n)) \qquad (i, j \le n),$$

and $I_i(n) = O_j(n) = 0$ for $i, j > n$.

**Theorem.** For every choice of networks:

1. $\sup_i I_i(n) \le \theta/n$, so the sequence $(I_i(n))_{i \ge 1}$ converges to $0$ uniformly in $i$.
2. $\limsup_{n \to \infty} O_j(n) \le \bar\alpha_j$ for every $j$.

**Proof.**

1. $I_i(n) \le \frac{1}{n} \sum_j \alpha_{ij} \le \theta/n$, because $0 \le \alpha_{ij}(S(n)) \le \alpha_{ij}$.
2. For $n \ge j$, $O_j(n) \le \frac{1}{n} \sum_{i \le n} \alpha_{ij}$, and the right side converges to $\bar\alpha_j$. ∎

These bounds hold for every realization of the productivities. The random part of the source's theorem is a lower bound on outdegrees: [outdegrees of large endogenous production networks](outdegrees-of-large-endogenous-production-networks.md).

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 6.2, the normalized indegrees and outdegrees, Assumption 5′ and Theorem 10, parts 1 and 2, pp. 61–62, and their proofs in Appendix A, pp. 79–80.
