# Core of a graph game and negative cuts

This page concerns the cooperative game that a weighted graph defines on its vertices, where a coalition earns the total weight of the edges it spans. It asks when the core of this game is nonempty, and how that question relates to the cuts of the graph and to the Shapley value.

Let $G$ be a finite undirected graph without loops, with vertex set $N$, $n = |N|$, and real edge weights (possibly negative). Write $w_{ij}$ for the weight of the edge $\{i,j\}$, and set $w_{ij} = 0$ when $i$ and $j$ are not adjacent. The cooperative game on its vertex set is $v_G(S) =$ the total weight of the edges with both endpoints in $S$, that is $v_G(S) = \sum_{\{i,j\} \subseteq S} w_{ij}$ for $S \subseteq N$.

For $S \subseteq N$, the weight of the cut between $S$ and its complement is $w(S, N \setminus S) = \sum_{i \in S,\, j \in N \setminus S} w_{ij}$. A negative cut is a vertex set $S$ with $w(S, N \setminus S) < 0$.

The core of a game $v$ on $N$ is the set of allocations $x \in \mathbb{R}^N$ with $\sum_{i \in N} x_i = v(N)$ and $\sum_{i \in S} x_i \ge v(S)$ for every $S \subseteq N$. The Shapley value of $v$ is the vector $\phi(v)$ given by Shapley's formula
$$\phi_i(v) = \sum_{S \subseteq N \setminus \{i\}} \frac{|S|!\,(n-|S|-1)!}{n!}\bigl(v(S \cup \{i\}) - v(S)\bigr).$$

**Theorem.** Let $G$ be a finite undirected graph without loops, with real edge weights (possibly negative), and let $v_G$ be the game above. Then the following are equivalent: the core of $v_G$ is nonempty; $G$ has no negative cut (no vertex set $S$ for which the total weight of edges between $S$ and its complement is negative); the Shapley value lies in the core.

The source takes integer weights. The statement and its proof hold verbatim for real weights.

## Depends on

- [Cooperative game with transferable utility](shapley-value/coop-game.md)
- [Core allocation](bondareva-shapley-theorem/is-core-allocation.md)
- [Shapley's formula](shapley-value/shapley-formula.md)

## Proof depends on

- [Core allocation](bondareva-shapley-theorem/is-core-allocation.md)
- [Shapley value of a graph game](shapley-value-of-a-graph-game.md)

## Related topics

- [Bondareva–Shapley theorem](bondareva-shapley-theorem/bondareva-shapley.md)

## Sources

- X. Deng and C. H. Papadimitriou, *On the Complexity of Cooperative Solution Concepts*, Math. Oper. Res. 19(2) (1994), 257–266, Lemmas 1 and 2. <https://yhwu-is.github.io/Teach/ec/seminar/25sp/On%20the%20Complexity%20of%20Cooperative%20Solution%20Concepts.pdf>
