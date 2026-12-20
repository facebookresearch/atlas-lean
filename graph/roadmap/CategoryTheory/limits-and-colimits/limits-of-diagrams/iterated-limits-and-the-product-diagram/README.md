# Iterated limits and the product diagram

Let $F$ assign a $K$-diagram in a category $C$ functorially to each object of a category $J$. Assume $C$ has $K$-shaped limits. Write $D(j,k)=F(j)(k)$ for the associated diagram on $J\times K$, and $L(j)=\lim_k F(j)(k)$ for the diagram of inner limits. If $D$ and $L$ have limits, then $\lim_{(j,k)}D(j,k)$ is canonically isomorphic to $\lim_j L(j)$.

## Idea

A compatible cone over the product index gives a compatible cone in the second variable for each first index. The remaining compatibility equations assemble the resulting maps in the first variable.

## Statements

- [Comparison with an iterated limit](comparison-with-an-iterated-limit.md) — `CategoryTheory.Limits.limitUncurryIsoLimitCompLim`.
