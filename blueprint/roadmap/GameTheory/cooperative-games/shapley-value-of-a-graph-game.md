# Shapley value of a graph game

This page concerns the cooperative game that a weighted graph defines on its vertices, where a coalition earns the total weight of the edges it spans. It asks what the Shapley value of each vertex is in this game.

Let $G$ be a finite undirected graph without loops, with vertex set $N$, $n = |N|$, and real edge weights (possibly negative). Write $w_{ij}$ for the weight of the edge $\{i,j\}$, and set $w_{ij} = 0$ when $i$ and $j$ are not adjacent. The cooperative game on its vertex set is $v_G(S) =$ the total weight of the edges with both endpoints in $S$, that is $v_G(S) = \sum_{\{i,j\} \subseteq S} w_{ij}$ for $S \subseteq N$. The Shapley value of vertex $i$ in a game $v$ on $N$ is given by Shapley's formula
$$\phi_i(v) = \sum_{S \subseteq N \setminus \{i\}} \frac{|S|!\,(n-|S|-1)!}{n!}\bigl(v(S \cup \{i\}) - v(S)\bigr).$$

**Theorem.** Let $G$ be a finite undirected graph without loops, with real edge weights (possibly negative), and let $v_G$ be the game above. Then the Shapley value of vertex $i$ is half the total weight of the edges incident to $i$: $\phi_i(v_G) = \frac{1}{2} \sum_{j \in N \setminus \{i\}} w_{ij}$.

The source takes integer weights. The statement and its proof hold verbatim for real weights.

## Depends on

- [Cooperative game with transferable utility](shapley-value/coop-game.md)
- [Shapley's formula](shapley-value/shapley-formula.md)

## Proof depends on

- [Shapley's formula](shapley-value/shapley-formula.md)

## Related topics

- [Efficient value](shapley-value/is-efficient.md)

## Sources

- X. Deng and C. H. Papadimitriou, *On the Complexity of Cooperative Solution Concepts*, Math. Oper. Res. 19(2) (1994), 257–266, Theorem 1. <https://yhwu-is.github.io/Teach/ec/seminar/25sp/On%20the%20Complexity%20of%20Cooperative%20Solution%20Concepts.pdf>
