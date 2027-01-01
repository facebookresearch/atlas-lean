# Recursion for occupancy moments by stage

Let $(X_n)_{n\ge 0}$ be an [inhomogeneous Markov chain](../../is-stage-chain.md)
with a finite set $S$ of living stages, initial probability vector $v$ on $S$
and an absorbing death state. Each $B(n)$ is column sub-stochastic:
$B_{ij}(n)$ is the probability of moving from stage $j$ to stage $i$ between
$n$ and $n+1$, and the column deficit is the probability of death.

For any $R\subseteq S$, let $D_R$ be the diagonal matrix with ones on $R$
and zeros elsewhere. Let $A_R(n)=\#\{0\le t<n:X_t\in R\}$. For integers
$k,n\ge 0$, define the vector $m^R_k(n)$ by

$$
\bigl(m^R_k(n)\bigr)_j=\sum_{a=0}^n a^k\,\mathbb P\{A_R(n)=a,\ X_n=j\},
\qquad j\in S,\quad 0^0=1.
$$

The initial values are $m^R_0(0)=v$ and $m^R_k(0)=0$ for $k\ge 1$.
For all integers $k,n\ge 0$,

$$
m^R_k(n+1)=B(n)\left(m^R_k(n)+D_R\sum_{i=1}^k\binom{k}{i}m^R_{k-i}(n)\right).
$$

For $k=0$ the sum is empty and the recursion is $m^R_0(n+1)=B(n)m^R_0(n)$.

## Sources

- George Chappelle, Alan Hastings, Martin Rasmussen, "Occupancy times for time-dependent stage-structured models", arXiv:2012.00196 (2020), Section 2: Propositions 1–3, Definition 1, Theorem 1; Section 3 (Southern Fulmar application), <https://doi.org/10.48550/arXiv.2012.00196>.
