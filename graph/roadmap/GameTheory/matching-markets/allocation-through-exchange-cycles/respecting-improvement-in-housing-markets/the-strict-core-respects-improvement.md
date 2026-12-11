# The strict core respects improvement

In a [Shapley-Scarf housing market](../../housing-markets/shapley-scarf-housing-markets.md) with agents $N$, let $\tilde\succ$ be an [improvement for agent $i$](improvements-for-an-agent-in-a-housing-market.md) with respect to $\succ$. If $x$ is in the strict core of $(N, \succ)$ and $\tilde x$ is in the strict core of $(N, \tilde\succ)$, then

$$\tilde x(i) \succeq_i x(i),$$

where $x(i)$ is the house agent $i$ receives at $x$. When agent $i$'s house becomes more attractive to the others, $i$ is not worse off at the strict core.

## Depends on

- [Shapley-Scarf housing markets](../../housing-markets/shapley-scarf-housing-markets.md)
- [Improvements for an agent in a housing market](improvements-for-an-agent-in-a-housing-market.md)

## Proof depends on

- [Top trading cycles for housing markets](../../housing-markets/top-trading-cycles-for-housing-markets.md)

With strict preferences the strict core consists of the single allocation found by the top trading cycles algorithm (Roth and Postlewaite), so $x$ and $\tilde x$ are the outcomes of that algorithm for $\succ$ and $\tilde\succ$. The source changes one agent $j \ne i$ at a time, each step again being an improvement for $i$. If $j$ still ranks $x(j)$ above $i$ under $\tilde\succ_j$, the algorithm runs as before and $\tilde x = x$. Otherwise the source records, for the run of the algorithm under $\succ$, the trading-cycle edges and the edges into each cycle from agents still present, and distinguishes three cases.

- If neither of $i$ and $j$ reaches the other in this graph, or $j$ reaches $i$ through an edge into a cycle, then $j$ is not among the agents reachable from $i$. Those agents form the same trading cycles under $\tilde\succ$, so $\tilde x(i) = x(i)$.
- If $i$ and $j$ lie on one trading cycle, the path from $i$ to $j$ on that cycle closes with the edge from $j$ to $i$ into a trading cycle under $\tilde\succ$, and again $\tilde x(i) = x(i)$.
- If $i$ reaches $j$ through an edge into a cycle, the best path from $i$ to $j$ closes with the edge from $j$ to $i$ into a trading cycle under $\tilde\succ$. The edge leaving $i$ on it points to $x(i)$ or to a house $i$ prefers to $x(i)$, so $\tilde x(i) \succeq_i x(i)$.

## Sources

- Péter Biró, Flip Klijn, Xenia Klimentova and Ana Viana, "Shapley–Scarf housing markets: Respecting improvement, integer programming, and kidney exchange", Mathematics of Operations Research 49 (2024), 1938–1972, Section 3.1, Theorem 1 and its proof, and Section 3.2, Theorem 3, of which this is the case of strict preferences; read in the published article. <https://doi.org/10.1287/moor.2022.0092>
