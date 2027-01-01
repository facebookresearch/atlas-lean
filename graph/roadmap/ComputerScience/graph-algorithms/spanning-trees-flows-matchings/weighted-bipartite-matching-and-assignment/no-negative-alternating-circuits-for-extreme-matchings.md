# An extreme bipartite matching leaves no negative alternating circuit

Let $G = (V, E)$ be a finite bipartite graph with colour classes $U$ and $W$, let $w : E \to \mathbb{R}$ be edge weights, and let $M$ be a matching that is *extreme*: $w(M) \ge w(N)$ for every matching $N$ with $|N| = |M|$, where $w(F) = \sum_{e \in F} w(e)$. Let $D$ be the directed graph on $V$ obtained by orienting each edge $e = uw$ with $u \in U$ and $w \in W$ from $w$ to $u$ if $e \in M$ and from $u$ to $w$ if $e \notin M$, and give the arc of $e$ the length $l(e) = w(e)$ if $e \in M$ and $l(e) = -w(e)$ if $e \notin M$. Then every directed circuit of $D$ has nonnegative length.

For $M = \emptyset$ every arc of $D$ runs from $U$ to $W$, so $D$ has no directed circuit at all.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI and University of Amsterdam, version of 23 March 2017, <https://homepages.cwi.nl/~lex/files/dict.pdf>, §3.5, p. 48, Theorem 3.5 and its proof, with the orientation (19) of §3.4, p. 45, and the length function (22) of §3.5, p. 47. The case $M = \emptyset$ is immediate.
