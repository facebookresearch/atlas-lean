# Encoding role-chain constraints in the SE fragment

In Problem 1 of Pareti, Konstantinidis and Mogavero, the input specifies words in binary relation symbols $R_1,\ldots,R_n$ for each of $P_i,Q_i$ ($0\leq i\leq m$). Each word denotes the composition of its relations. The constraints ask for $P_i=Q_i$ for $1\leq i\leq m$ but $P_0\ne Q_0$.

The encoding uses a fresh binary relation $R$ and separate binary names for the specified paths $P_i,Q_i$. Write $xU$ for the set of endpoints of the path or relation $U$ from $x$. For each name $Z$ among the $P_i,Q_i$, let $w_Z$ be its specified path. The constraint $\psi(x)$ is the conjunction of the following conditions:

- $x(RR_j)=xR$ for every $1\leq j\leq n$, where $RR_j$ follows $R$ then $R_j$.
- For every $1\leq i\leq m$ and every $y\in xR$, one has $yP_i=yQ_i$. For $i=0$ this universal condition is **negated**: some $y\in xR$ has $yP_0\ne yQ_0$.
- For every $y\in xR$ and each name $Z$, one has $yw_Z=yZ$.

Thus the path names are tied to their defining chains at the $R$-successors; the defining condition is not imposed at unrelated points. The path compositions use **S** and their comparison with named relations uses **E**.

## Depends on

- [Shape Constraint Logic: paths, constraints and sentences](scl-feature-fragments.md)
- [Role-value maps and the sets of endpoints of role lists](role-value-map-subsumption.md)

## Proof depends on

None; this is the formula used in the reduction.

## Sources

- P. Pareti, G. Konstantinidis and F. Mogavero, [*Satisfiability and containment of recursive SHACL*](https://doi.org/10.1016/j.websem.2022.100721), *Journal of Web Semantics* 74 (2022), 100721. [arXiv:2108.13063v2](https://arxiv.org/pdf/2108.13063v2#page=42), §7.2, Problem 1 and proof of Theorem 16, pp. 42–43 (the conjuncts $\delta_j$, $\psi_i$ and $\gamma_Z$).
