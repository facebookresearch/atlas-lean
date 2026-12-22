# Partition of unity and overlap of the grid cutoffs

Let $d,N$ be positive integers. On $Q=[0,1]^d$ take the grid cutoffs $\phi_m$ with $m\in G_N=\{0,\ldots,N\}^d$ and profile $\psi$. They form a partition of unity:

$$
\sum_{m\in G_N}\phi_m(x)=1\qquad(x\in Q).
$$

The supremum of $|\psi|$ on the real line and that of each $|\phi_m|$ on $Q$ are both one. The support of $\phi_m$, the closure in $Q$ of its nonzero set, satisfies

$$
\operatorname{supp}\phi_m\subseteq
\left\{x\in Q:\left|x_j-\frac{m_j}{N}\right|<\frac1N\text{ for }1\le j\le d\right\}.
$$

Each point of $Q$ lies in at most $2^d$ of these supports.

## Depends on

- [Grid cutoffs on the cube](grid-cutoffs-on-the-cube.md)

## Sources

- D. Yarotsky, *Error bounds for approximations with deep ReLU networks*, [Neural Networks 94 (2017), 103–114](https://doi.org/10.1016/j.neunet.2017.07.002), read as [arXiv:1610.01145v3](https://arxiv.org/abs/1610.01145v3), §3.2, proof of Theorem 1, (5)–(7) and the overlap bound before (10), pp. 10–11.
