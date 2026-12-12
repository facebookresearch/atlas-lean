# Bird: minimum-cost spanning tree games have nonempty cores

In a minimum-cost spanning tree game with an immovable source, charging each player the cost of the edge to its parent in a minimum spanning tree rooted at the source gives a core allocation, so the core of every such game is nonempty.

**Theorem (Bird, 1976).** Let $N = \{1, \dots, n\}$, $n \ge 1$, be a set of players and $0 \notin N$ a source, and let $c$ assign a nonnegative real cost to every edge of the complete graph $G$ on $N \cup \{0\}$. For $\emptyset \ne S \subseteq N$ let $C(S)$ be the minimum cost of a spanning tree of the complete graph on $S \cup \{0\}$, and let $C(\emptyset) = 0$. Let $T$ be a minimum spanning tree of $G$, rooted at $0$, and for each player $i$ let $x_i = c(\{i, p(i)\})$, where $p(i)$ is the parent of $i$ in $T$. Then $\sum_{i \in N} x_i = C(N)$ and $\sum_{i \in S} x_i \le C(S)$ for every $S \subseteq N$; that is, $x$ lies in the core of the cost game $(N, C)$, which is therefore nonempty.

## Expansion

Efficiency holds because the edges $\{i, p(i)\}$, $i \in N$, are exactly the $n$ edges of $T$. For a nonempty coalition $S$, let $T_S$ be a minimum spanning tree of $S \cup \{0\}$, and add to it the edges $\{i, p(i)\}$ for all $i \notin S$. The resulting graph has $|S| + (n - |S|) = n$ edges on the $n + 1$ vertices of $G$, and it is connected: following parents in $T$ from any player $i \notin S$ leads, after finitely many steps, to a vertex of $S \cup \{0\}$, since every parent chain in $T$ ends at the root $0$, and $T_S$ connects $S \cup \{0\}$. A connected graph with $n + 1$ vertices and $n$ edges is a spanning tree, so its cost is at least $c(T) = \sum_{i \in N} x_i$ by minimality of $T$. Thus $C(S) + \sum_{i \notin S} x_i \ge \sum_{i \in N} x_i$, which rearranges to $\sum_{i \in S} x_i \le C(S)$; for $S = \emptyset$ both sides are $0$.

Key unstated prerequisites needed before this node is ready for formalization:

- Rooted spanning trees, parent maps and the fact that every parent chain ends at the root.
- A connected graph with one more vertex than edges is a tree.
- The core of a cost-sharing game.

## Depends on

- [Core allocation](is-core-allocation.md)

## Proof depends on

- [Core allocation](is-core-allocation.md)

## Sources

- C. G. Bird, "On cost allocation for a spanning tree: a game theoretic approach", *Networks* 6(4), 1976, 335–350, [https://doi.org/10.1002/net.3230060404](https://doi.org/10.1002/net.3230060404) (main theorem, stated in the abstract: every game generated from a minimum cost spanning tree with an immovable source has a core).
