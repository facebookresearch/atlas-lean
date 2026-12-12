# Conditional belief about the other bidders' types

For weights $p$ on the type profiles,
the conditional belief of type $s_i$ of bidder $i$ is the vector $s \mapsto p(s_i, s) / \Pr[s_i]$
indexed by the profiles $s$ of the other bidders' types, where $p(s_i, s)$ is the weight of the
profile in which bidder $i$ has type $s_i$ and the others have the types $s$, and $\Pr[s_i]$ is
the total weight of the profiles in which bidder $i$ has type $s_i$
(`FiniteRevenueProgram.sliceMass`); the belief is the zero vector when $\Pr[s_i] = 0$.

## Sources

- introduced here, for the conditional probability $\pi(v_{-i} \mid v_i)$ of the other buyers' values $v_{-i}$ given the value $v_i$ of buyer $i$ in D. Mishra, *Correlation and full surplus extraction*, lecture slides, Indian Statistical Institute (2020), slide "The model", which is stated there for a probability $\pi$ on the profiles of values $v_j$, each in a finite set $V_j$.
