# Recursion for the joint law of occupancy time and stage

Let $(X_n)_{n\ge 0}$ be an [inhomogeneous Markov chain](../../is-stage-chain.md)
with a finite set $S$ of living stages, initial probability vector $v$ on $S$
and an absorbing death state. The column sub-stochastic matrix $B(n)$ gives
transition probabilities from stage $k$ at time $n$ to stage $j$ at time
$n+1$ in entry $B_{jk}(n)$, with the column deficit giving the probability of death.

For any $R\subseteq S$, write $A_R(n)=\#\{0\le t<n:X_t\in R\}$ and
$p^R_j(a,n)=\mathbb P\{A_R(n)=a,\ X_n=j\}$. The initial law is
$p^R(0,0)=v$ and $p^R(a,0)=0$ for all integers $a>0$.
For every $j\in S$ and all integers $a,n\ge 0$, the discrete
McKendrick–von Foerster equation and its boundary condition are

$$
\begin{aligned}
p^R_j(a+1,n+1)&=\sum_{k\in R}B_{jk}(n)p^R_k(a,n)
  +\sum_{k\in S\setminus R}B_{jk}(n)p^R_k(a+1,n),\\
p^R_j(0,n+1)&=\sum_{k\in S\setminus R}B_{jk}(n)p^R_k(0,n).
\end{aligned}
$$

## Sources

- George Chappelle, Alan Hastings, Martin Rasmussen, "Occupancy times for time-dependent stage-structured models", arXiv:2012.00196 (2020), Section 2: Propositions 1–3, Definition 1, Theorem 1; Section 3 (Southern Fulmar application), <https://doi.org/10.48550/arXiv.2012.00196>.
