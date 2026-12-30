# Moments of lifetime occupancy time

Let $(X_n)_{n\ge 0}$ be an [inhomogeneous Markov chain](../../is-stage-chain.md)
with a finite set $S$ of living stages, initial probability vector $v$ on $S$
and an absorbing death state $\dagger$. From stage $j$ at time $n$, the probability
of moving to $i\in S$ at time $n+1$ is $B_{ij}(n)$, and that of dying is
$b_j(n)=1-\sum_{i\in S}B_{ij}(n)$. Thus each $B(n)$ is column sub-stochastic.

For any $R\subseteq S$, let $D_R$ be the diagonal matrix with ones on $R$
and zeros elsewhere. Write $A_R(n)=\#\{0\le t<n:X_t\in R\}$. Let $N$ be
the first time $X_n=\dagger$ and $\tau_R=A_R(N)$ the lifetime occupancy time.
If death never occurs, set both $N$ and $\tau_R$ to $\infty$.
For integers $k,n\ge 0$, define the vector $m^R_k(n)$ by

$$
\bigl(m^R_k(n)\bigr)_j=\sum_{a=0}^n a^k\,\mathbb P\{A_R(n)=a,\ X_n=j\},
\qquad j\in S,\quad 0^0=1.
$$

For every integer $k\ge 0$, the moment on the event of finite lifetime satisfies

$$
\int_{\{N<\infty\}}\tau_R^k\,d\mathbb P
=\sum_{n=0}^{\infty}b(n)^T\left(m^R_k(n)+D_R\sum_{i=1}^k\binom{k}{i}m^R_{k-i}(n)\right).
$$

The equality is in $[0,\infty]$, with an empty inner sum for $k=0$.
If $\mathbb P\{N<\infty\}=1$, the same series equals $\mathbb E[\tau_R^k]$.
The restriction to finite lifetimes and the inclusion of $k=0$ are extensions here.

## Sources

- George Chappelle, Alan Hastings, Martin Rasmussen, "Occupancy times for time-dependent stage-structured models", arXiv:2012.00196 (2020), Section 2: Propositions 1–3, Definition 1, Theorem 1; Section 3 (Southern Fulmar application), <https://doi.org/10.48550/arXiv.2012.00196>.
