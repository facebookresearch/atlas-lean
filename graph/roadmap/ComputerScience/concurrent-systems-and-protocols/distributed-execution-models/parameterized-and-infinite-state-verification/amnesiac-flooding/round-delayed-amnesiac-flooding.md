# Round-delayed amnesiac flooding

Let $G=(V,E)$ be a finite simple undirected graph in which any two vertices are joined by a path. Fix a source $g_0\in V$ and write $N(v)$ for the neighbours of $v$. A delay function $d:\mathbb N\times V\times E\to\{0,1\}$ controls each direction of transmission separately. For $e$ incident to $v$, the value $d(j,v,e)=1$ blocks sends from $v$ along $e$ in round $j$; zero allows them. Each vertex knows its outgoing delays for the round. The *finite delay property* requires that for each such $(v,e)$ every consecutive run of blocked rounds be finite.

In round-delayed amnesiac flooding with such a delay function, the state of a vertex records whether it holds the message, the set of neighbours that delivered it in the current round and the set of pending destinations. At round zero only $g_0$ holds the message. Its destinations are $N(g_0)$, all other destination sets are empty and no vertex has received a transmission.

In each round $j\ge 1$ the vertices act simultaneously. Each holder sends to every destination pending at the end of round $j-1$ for which the outgoing transmission is allowed. Let $R$ be the set of senders to a vertex $v$ in this round and $B$ the set of its old destinations blocked in this round. The new sender set at $v$ is $R$.

- If $R\ne\varnothing$, the new destinations are $N(v)\setminus R$, replacing the old set.
- If $R=\varnothing$, the new destinations are $B$.

The vertex holds the message at the end of the round exactly when $R$ or $B$ is nonempty. Flooding terminates if there is a round at which no vertex holds the message.

## Depends on

- [Finite simple graph](../../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)

## Sources

- Oluwatobi Alafin, George B. Mertzios and Paul G. Spirakis, [*Round-delayed amnesiac flooding*](https://mertzios.net/papers/Jour/Jour_Round-Delayed-Amnesiac-Flooding.pdf), Theoretical Computer Science 1075 (2026), article 115956, §§3.1 to 3.3, pp. 5 to 8, Definitions 1 to 3 and the state update rules (authors’ copy).
