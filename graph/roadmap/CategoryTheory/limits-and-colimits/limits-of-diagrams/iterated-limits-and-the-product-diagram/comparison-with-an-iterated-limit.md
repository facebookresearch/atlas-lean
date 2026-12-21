# Comparison with an iterated limit

Let $F$ assign a $K$-diagram in a category $C$ functorially to each object of a category $J$. Assume $C$ has $K$-shaped limits. Write $D(j,k)=F(j)(k)$ for the associated diagram on $J\times K$, and $L(j)=\lim_k F(j)(k)$ for the diagram of inner limits. If $D$ and $L$ have limits, then $\lim_{(j,k)}D(j,k)$ is canonically isomorphic to $\lim_j L(j)$.

Source: Mathlib, [`CategoryTheory.Limits.limitUncurryIsoLimitCompLim`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Fubini.lean#L401 "CategoryTheory.Limits.limitUncurryIsoLimitCompLim").
