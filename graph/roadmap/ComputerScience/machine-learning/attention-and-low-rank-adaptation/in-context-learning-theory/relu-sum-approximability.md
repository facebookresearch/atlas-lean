# Uniform approximation by a bounded sum of ReLUs

Let $k$ and $M$ be positive integers, $R>0$, and $C,\varepsilon\ge0$. Write $\sigma(t)=\max\{t,0\}$ for the ReLU function on $\mathbb R$. A function $g:\mathbb R^k\to\mathbb R$ is $(\varepsilon,R,M,C)$-approximable by a sum of ReLUs if there are $a_m\in\mathbb R^{k+1}$ and $c_m\in\mathbb R$ for $1\le m\le M$ such that $\|a_m\|_1\le1$ for each $m$, $\sum_{m=1}^M|c_m|\le C$, and

$$\sup_{z\in[-R,R]^k}\left|g(z)-\sum_{m=1}^M c_m\sigma(a_m^\top[z;1])\right|\le\varepsilon.$$

Here $[z;1]$ appends a constant coordinate to $z$, and $\|a_m\|_1$ is the sum of the absolute values of its coordinates.

## Depends on

None.

## Proof depends on

None.

## Sources

- Y. Bai, F. Chen, H. Wang, C. Xiong, and S. Mei, "Transformers as Statisticians: Provable In-Context Learning with In-Context Algorithm Selection", Advances in Neural Information Processing Systems 36 (2023), arXiv:2306.04637v2, Section 3.5, Definition 12, p. 10.
