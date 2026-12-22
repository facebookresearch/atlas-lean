# Positional encoding of a train–validation split

Let $d,N,D$ be integers with $d\ge1$, $N\ge2$, and $D\ge d+3$. Consider a prompt with $N$ labeled examples in $\mathbb R^d\times\mathbb R$ followed by one query in $\mathbb R^d$. Fix a partition of the labeled indices $\{1,\ldots,N\}$ into a nonempty training set $T$ and a nonempty validation set $V$. The positional block following the $d$ feature coordinates and the label coordinate in column $i$ is $p_i=[0_{D-d-3};1;t_i]$, where $0_r$ is a block of $r$ zeros (empty when $r=0$) and

$$t_i=\begin{cases}1&i\in T,\\-1&i\in V,\\0&i=N+1.\end{cases}$$

The query column has zero in its label coordinate.

## Depends on

- [In-context learning prompt encoding and population risk](in-context-learning-prompt-and-risk.md)

## Proof depends on

None.

## Sources

- Y. Bai, F. Chen, H. Wang, C. Xiong, and S. Mei, "Transformers as Statisticians: Provable In-Context Learning with In-Context Algorithm Selection", Advances in Neural Information Processing Systems 36 (2023), arXiv:2306.04637v2, Section 4.1, positional encoding preceding Proposition 15, p. 12.
