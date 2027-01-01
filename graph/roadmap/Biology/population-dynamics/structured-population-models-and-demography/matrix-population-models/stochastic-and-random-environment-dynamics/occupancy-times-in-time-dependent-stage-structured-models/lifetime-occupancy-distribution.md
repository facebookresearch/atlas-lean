# Distribution of lifetime occupancy time

Let $(X_n)_{n\ge 0}$ be an [inhomogeneous Markov chain](../../is-stage-chain.md)
with a finite set $S$ of living stages, initial probability vector $v$ on $S$
and an absorbing death state $\dagger$. From stage $j$ at time $n$, the probability
of moving to $i\in S$ at time $n+1$ is $B_{ij}(n)$, and that of dying is
$b_j(n)=1-\sum_{i\in S}B_{ij}(n)$. Thus each $B(n)$ is column sub-stochastic.

For any $R\subseteq S$, put $A_R(n)=\#\{0\le t<n:X_t\in R\}$ and
$p^R_j(a,n)=\mathbb P\{A_R(n)=a,\ X_n=j\}$. Let $N$ be the first time
$X_n=\dagger$ and $\tau_R=A_R(N)$ the number of visits to $R$ before death.
If death never occurs, set both $N$ and $\tau_R$ to $\infty$.

For every integer $a\ge 0$, the following series converge to the indicated probabilities:

$$
\mathbb P\{\tau_R=0\}=\sum_{n=0}^\infty\sum_{j\in S\setminus R}b_j(n)p^R_j(0,n),
$$

$$
\mathbb P\{\tau_R=a+1\}=\sum_{n=0}^\infty\left(
  \sum_{j\in R}b_j(n)p^R_j(a,n)+\sum_{j\in S\setminus R}b_j(n)p^R_j(a+1,n)\right).
$$

The case of zero visits and the convention for infinite lifetimes are extensions here.

## Sources

- George Chappelle, Alan Hastings, Martin Rasmussen, "Occupancy times for time-dependent stage-structured models", arXiv:2012.00196 (2020), Section 2: Propositions 1–3, Definition 1, Theorem 1; Section 3 (Southern Fulmar application), <https://doi.org/10.48550/arXiv.2012.00196>.
