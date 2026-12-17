# Chvátal–Erdős: the biased Maker–Breaker spanning tree game

In the Maker–Breaker game on the edges of $K_n$ in which Breaker moves first and claims $b$ edges per turn while Maker claims one and wants a spanning tree, Breaker wins for $b > (1 + \varepsilon) n / \ln n$ and Maker wins for $b < n / ((4 + \varepsilon) \ln n)$, for all large $n$.

**Theorem (Chvátal and Erdős, 1978).** For integers $n \ge 2$ and $b \ge 1$, let $T(n, b)$ be the following game on the edge set of the complete graph $K_n$. Breaker and Maker take turns, Breaker moving first; in each turn Breaker claims $b$ previously unclaimed edges (all remaining unclaimed edges if fewer than $b$ remain) and Maker claims one previously unclaimed edge. Play ends when every edge is claimed, and Maker wins if Maker's edges contain a spanning tree of $K_n$; otherwise Breaker wins. Here $\ln$ is the natural logarithm. For every $\varepsilon > 0$ there is $n(\varepsilon)$ such that for every $n > n(\varepsilon)$:

- if $b > (1 + \varepsilon)\, n / \ln n$, then Breaker has a winning strategy for $T(n, b)$;
- if $b < n / ((4 + \varepsilon) \ln n)$, then Maker has a winning strategy for $T(n, b)$.

## Expansion

Both bounds rest on the *box game* $B(k, t, m)$: $k$ pairwise disjoint boxes of total size $t$ whose sizes differ by at most one; Breaker claims one element per move and Maker claims $m$ elements per move, Breaker moving first, and Maker wins by filling a box. Maker wins $B(k, t, m)$ if and only if $t \le f(k, m)$, where $f(1, m) = 0$ and $f(k, m) = \lfloor k (f(k - 1, m) + m) / (k - 1) \rfloor$, and $(m - 1) k \sum_{i=1}^{k - 1} 1/i \le f(k, m) \le m k \sum_{i=1}^{k - 1} 1/i$. Breaker's strategy for the spanning tree game has two stages: in at most $k = \lceil n / (2 \ln n) \rceil$ moves Breaker builds a clique $C$ of $k$ vertices in Breaker's edges such that no Maker edge touches $C$ (each move adds two vertices untouched by Maker, and Maker's reply removes at most one); then Breaker plays the role of Maker in the box game whose boxes are the edge sets joining each vertex of $C$ to the vertices outside $C$, so that Breaker claims all the edges at some vertex of $C$, which Maker can then never connect. Maker's side follows from a general theorem on multigraphs: if every vertex $v$ is joined by more than $2b \sum_{i=1}^{n} 1/i$ edges to every set $S \not\ni v$ with $|S| \ge n/2$, then Maker wins by always adding an unclaimed edge out of a component of Maker's graph whose least Breaker degree is largest; for $K_n$ this condition holds when $b < n / ((4 + \varepsilon) \ln n)$ and $n$ is large.

Key unstated prerequisites needed before this node is ready for formalization:

- The $(1 : b)$ Maker–Breaker game with Breaker moving first, including the convention for a final move with fewer than $b$ free edges.
- The box game and the recursion and harmonic-sum bounds for $f(k, m)$.
- The harmonic-number estimate $\sum_{i=1}^{n} 1/i = \ln n + O(1)$ used to compare the box-game and degree conditions with $n / \ln n$.
- The potential argument behind Maker's component-growing strategy on multigraphs.

## Depends on

- [Maker wins the biased game with Breaker moving first](maker-wins-breaker-first.md)
- [Maker can force a win in the biased Maker-Breaker game](maker-can-force.md)
- [Edges of the complete graph $K_n$](complete-board.md)

## Proof depends on

- [Maker wins the biased game with Breaker moving first](maker-wins-breaker-first.md)
- [Maker can force a win in the biased Maker-Breaker game](maker-can-force.md)
- [Edges of the complete graph $K_n$](complete-board.md)

## Sources

- Václav Chvátal and Paul Erdős, "Biased positional games", *Annals of Discrete Mathematics* 2, 1978, 221–229, [https://doi.org/10.1016/S0167-5060%2808%2970335-2](https://doi.org/10.1016/S0167-5060%2808%2970335-2) (Section 1 for the conventions, with Breaker moving first; Section 2, Theorem 2.1 for the box game; Section 3, Theorem 3.1 for Breaker's win, Theorem 3.2 for the multigraph criterion and Corollary 3.3 for Maker's win).
