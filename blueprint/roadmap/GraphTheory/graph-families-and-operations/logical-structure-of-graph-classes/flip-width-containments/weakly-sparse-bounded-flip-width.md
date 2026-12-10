# Bounded expansion is weak sparsity plus bounded flip-width

A class $\mathcal C$ of finite simple graphs has bounded expansion if and only if it is weakly sparse and has bounded flip-width: for each finite radius $r$ there is a width bound valid for every $G\in\mathcal C$.

## Proof

Suppose $\mathcal C$ has bounded expansion. The forward containment gives bounded flip-width. For weak sparsity, choose an integer $t$ larger than the class bound on $\widetilde\nabla_1$. A subgraph $K_{t,t}$ would itself be a depth-one shallow topological minor with average degree $t$, contradicting that bound.

Conversely, weak sparsity and the bound at radius one give a common degeneracy bound $d$. Fix a depth $s\ge 1$ and take the class width bound $k_{s+1}$ at radius $s+1$. The shallow-density bound gives $\widetilde\nabla_s(G)\le D(s+1,k_{s+1},d)$ for every $G\in\mathcal C$. This is exactly bounded expansion; no bound uniform in $s$ is needed.

## Depends on

- [Bounded expansion via shallow topological minors](shallow-topological-density.md)
- [Weak sparsity](weak-sparsity.md)
- [Flip-width](../flip-width.md)

## Proof depends on

- [Bounded expansion implies bounded flip-width](bounded-expansion-implies-bounded-flip-width.md)
- [Radius-one flip-width and degeneracy](radius-one-and-degeneracy.md)
- [Flip-width and degeneracy bound shallow topological density](flip-width-bounds-shallow-density.md)

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023; full version arXiv:2302.00352v3, Theorem 2.5(3) and the proof of Theorem 6.3 from Theorems 5.6, 6.1 and 6.4.
