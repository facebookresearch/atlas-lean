# Wade and McCauley's condition for extinction-recolonization to increase population differentiation

In a metapopulation with migrant-pool recolonisation by $k$ founders, extinction and recolonisation increase differentiation over the island model exactly when $k \lt 2Nm + 1/2$.

Consider a metapopulation of many demes of $N$ diploids exchanging migrants at rate $m$, in which demes go extinct at rate $e$ and are recolonised by $k$ founders drawn from the whole metapopulation (migrant pool) or from a single deme (propagule pool). Let $F_{ST}$ be the equilibrium differentiation and $F_{ST}^{(0)} \approx 1/(1 + 4Nm)$ its value without extinction.

**Theorem (Slatkin, 1977; Wade and McCauley, 1988).** The equilibrium $F_{ST}$ is explicit, and in the migrant-pool model

$$
F_{ST} \gt F_{ST}^{(0)} \iff k \lt 2Nm + \tfrac12,
$$

so extinction and recolonisation increase differentiation when colonists are few relative to migrants and decrease it otherwise. In the propagule-pool model they increase differentiation for all colonist numbers in the parameter range considered.

## Depends on

- [Wright's $F_{ST} = 1/(1 + 4Nm)$](../../population-genetics/wright-s-island-model/tendsto-island-equilibrium.md)
- [Equilibrium $F_{ST}$ of Wright's island model](../../population-genetics/wright-s-island-model/island-equilibrium.md)

## Proof depends on

- [Identity-by-descent recursion of the finite island model](../../population-genetics/wright-s-island-model/identity-recursion-of-the-finite-island-model.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Metapopulation model with extinction, recolonisation by $k$ founders and migration among extant demes.
2. Recursion for within-deme identity and equilibrium $F_{ST}$ under migrant-pool and propagule-pool colonisation.
3. Comparison with the island-model value and derivation of the threshold $k \lt 2Nm + 1/2$.

## Sources

- [Wade and McCauley, *Extinction and recolonization: their effects on the genetic differentiation of local populations*, Evolution (1988)](https://doi.org/10.1111/j.1558-5646.1988.tb02518.x)
- [Slatkin, *Gene flow and genetic drift in a species subject to frequent local extinctions*, Theoretical Population Biology (1977)](https://doi.org/10.1016/0040-5809(77)90045-4)
