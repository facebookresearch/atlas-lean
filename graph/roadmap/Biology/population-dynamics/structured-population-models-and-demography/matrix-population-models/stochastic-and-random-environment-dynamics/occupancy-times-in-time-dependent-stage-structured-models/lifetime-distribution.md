# Lifetime distribution in a time-dependent stage model

Let $(X_n)_{n\ge 0}$ be an [inhomogeneous Markov chain](../../is-stage-chain.md)
with a finite set $S$ of living stages, initial probability vector $v$ on $S$
and an absorbing death state $\dagger$. From stage $j$ at time $n$, the probability
of moving to $i\in S$ at time $n+1$ is $B_{ij}(n)$, and that of dying is
$b_j(n)=1-\sum_{i\in S}B_{ij}(n)$. Thus each $B(n)$ is column sub-stochastic.

Write $N=\min\{n\ge 0:X_n=\dagger\}$, taking $N=\infty$ if death never occurs.
Let $\Phi(n,0)=B(n-1)\cdots B(0)$ be the [forward product](../../forward-product.md),
with $\Phi(0,0)$ the identity. For every integer $n\ge 0$,

$$
\mathbb P\{N=n+1\}=b(n)^T\Phi(n,0)v.
$$

## Sources

- George Chappelle, Alan Hastings, Martin Rasmussen, "Occupancy times for time-dependent stage-structured models", arXiv:2012.00196 (2020), Section 2: Propositions 1–3, Definition 1, Theorem 1; Section 3 (Southern Fulmar application), <https://doi.org/10.48550/arXiv.2012.00196>.
