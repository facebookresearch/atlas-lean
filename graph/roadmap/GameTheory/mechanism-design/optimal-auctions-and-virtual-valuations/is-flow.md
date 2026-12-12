# Flow

For weights $f$ on a finite set $T$ of types, $\lambda$ is a flow if
$\lambda(t, r) \ge 0$ for all $t \in T$ and $r \in T \cup \{\varnothing\}$, and at every
type $t$ the inflow $f(t) + \sum_s \lambda(s, t)$ equals the outflow $\sum_r \lambda(t, r)$:
flow is conserved in the network where a source sends $f(t)$ into each type $t$, each type $t$
sends $\lambda(t, r)$ to $r$, and $\varnothing$ is the sink.

## Sources

- introduced here, for the flows of Y. Cai, N. R. Devanur and S. M. Weinberg, STOC 2016; SIAM J. Comput. 50(3) (2021), numbering of arXiv:1812.01577v1 (the version read): §3, Lemma 4, which are stated there for the probabilities $f_i(t_i)$ of the finitely many value-vector types of independent unit-demand or additive bidders.
