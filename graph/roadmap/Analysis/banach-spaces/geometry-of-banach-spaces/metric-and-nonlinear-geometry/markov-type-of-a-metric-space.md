# Markov type of a metric space

**Definition (Naor, §4, pp. 22–23, equation (40)).** Let $(M,d)$ be a metric space and let $p,K>0$. The space has Markov type $p$ with constant $K$ if the following inequality holds for every time-homogeneous Markov chain $(Z_t)_{t\ge 0}$ on a finite state set $S$ started in a stationary distribution $\pi$, whose transition probabilities $a_{ij}$ satisfy $\pi_i a_{ij}=\pi_j a_{ji}$ for all $i,j\in S$, for every map $f:S\to M$, and for every integer $t\ge 1$:

$$
\mathbb E\big[d(f(Z_t),f(Z_0))^p\big]\le K^p t\,\mathbb E\big[d(f(Z_1),f(Z_0))^p\big].
$$

Both expectations are taken under the law of the chain started at $\pi$.

## Sources

- A. Naor, *An introduction to the Ribe program*, Jpn. J. Math. 7 (2012), 167–233, [arXiv:1205.5993, §4, pp. 22–23, equation (40) and the preceding definition of a stationary reversible chain](https://arxiv.org/pdf/1205.5993#page=22).
