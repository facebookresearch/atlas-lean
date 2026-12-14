# Lagrangian duality upper bounds revenue by virtual welfare under flows

Consider a Bayesian auction with finitely many bidders $i$ and finitely many items $j$, in interim form. Each bidder $i$ has a finite set $T_i$ of types with positive weights $f_i(t) > 0$ (in the source, the prior probabilities of independent types), and type $t$ values item $j$ at $v_{ij}(t)$. The interim allocation entries $\pi_{ij}(t)$ and payments $p_i(t)$ are real, with no feasibility or probability constraints imposed on those arrays; a null report $\varnothing$, with allocation and payment $0$, stands for not participating. The [utility](../report-utility.md) of type $t$ reporting $r \in T_i$ is $\sum_j \pi_{ij}(r)\, v_{ij}(t) - p_i(r)$, and $0$ for $r = \varnothing$. The mechanism is [BIC and BIR](../is-bicand-bir.md) if every type of every bidder weakly prefers its truthful report to every report in $T_i \cup \{\varnothing\}$. For each bidder $i$ let $\lambda_i$ be a [flow](../is-flow.md): $\lambda_i(t, r) \ge 0$ for $t \in T_i$ and $r \in T_i \cup \{\varnothing\}$, conserved at every type in the network where a source sends $f_i(t)$ into each type $t$, each type $t$ sends $\lambda_i(t, r)$ to $r$, and $\varnothing$ is the sink. Its [virtual values](../flow-virtual-value.md) are

$$
\Phi_{ij}(t) = v_{ij}(t) - \frac{1}{f_i(t)} \sum_{s \in T_i} \lambda_i(s, t)\,\bigl(v_{ij}(s) - v_{ij}(t)\bigr).
$$

Then for every BIC and BIR mechanism $(\pi, p)$:

1. its [revenue](../revenue-5.md) $\sum_i \sum_{t} f_i(t)\, p_i(t)$ is at most its [virtual welfare](../virtual-welfare.md) $\sum_i \sum_{t} f_i(t) \sum_j \pi_{ij}(t)\, \Phi_{ij}(t)$;
2. equality holds if and only if every constraint carrying positive flow binds: whenever $\lambda_i(t, r) > 0$, type $t$ of bidder $i$ is indifferent between reporting $t$ and $r$;
3. for every set $F$ of interim allocations containing $\pi$ and every $c$ such that the virtual welfare of every $\pi' \in F$ is at most $c$, the revenue is at most $c$.

## Sources

- Y. Cai, N. R. Devanur, S. M. Weinberg, "A Duality-Based Unified Approach to Bayesian Mechanism Design", STOC 2016; SIAM Journal on Computing 50(3) (2021), arXiv:1812.01577v1, Section 3, Lemma 4, Definition 5 and Theorem 6. The source takes the types to be value vectors, the weights $f_i$ the probabilities of independent types and $F$ the set of feasible interim allocations; the statement for arbitrary positive weights and values is derived here.
