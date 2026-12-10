# Improvements for an agent in a housing market

Fix a [Shapley-Scarf housing market](../../housing-markets/shapley-scarf-housing-markets.md) and identify each agent with the house it owns, so that the set $N$ of agents is also the set of houses and $\succ_j$ is agent $j$'s strict preference over $N$. House $k$ is *acceptable* to $j$ under $\succ_j$ if $k \succeq_j j$. For another profile $\tilde\succ = (\tilde\succ_j)_{j \in N}$ of strict preferences over $N$ and an agent $i \in N$, $\tilde\succ$ is an *improvement for $i$ with respect to $\succ$* if:

1. $\tilde\succ_i = \succ_i$;
2. for every $j \ne i$ and every house $k$ acceptable to $j$ under $\succ_j$, $i \succ_j k$ implies $i \mathrel{\tilde\succ_j} k$;
3. for every $j \ne i$ and all houses $k, l \ne i$, $k \succ_j l$ if and only if $k \mathrel{\tilde\succ_j} l$.

Agent $i$'s own preference is unchanged, house $i$ can only move up in the other agents' rankings past houses they find acceptable, and each other agent's ranking of the other houses is unchanged.

## Depends on

- [Shapley-Scarf housing markets](../../housing-markets/shapley-scarf-housing-markets.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Péter Biró, Flip Klijn, Xenia Klimentova and Ana Viana, "Shapley–Scarf housing markets: Respecting improvement, integer programming, and kidney exchange", Mathematics of Operations Research 49 (2024), 1938–1972, Section 3, the definition of an improvement, stated there for weak preferences, here in the strict case, where its indifference clause is vacuous; read in the published article. <https://doi.org/10.1287/moor.2022.0092>
