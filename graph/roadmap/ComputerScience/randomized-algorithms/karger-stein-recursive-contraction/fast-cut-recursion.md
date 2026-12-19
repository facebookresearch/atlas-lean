# The Karger-Stein FastCut recursion

A multigraph $G$ over a vertex type $V$ is given by a list of vertices and a list of edges, each an ordered pair of vertices, counted with multiplicity; it is valid when its vertex list has no repeated entry and every edge joins two distinct vertices of the list. An edge of positive integer weight $w$ is represented by $w$ parallel occurrences, so drawing an occurrence uniformly at random draws an unordered pair with probability proportional to its weight (the masses of its two orientations added). A coloring is a map $X : V \to \{\mathrm{true}, \mathrm{false}\}$, and its weight $c_G(X)$ is the number of edge occurrences $(u, v)$ of $G$ with $X(u) \ne X(v)$. The terminal coloring of $G$ is $\mathrm{true}$ exactly at the first vertex of the list ($\mathrm{false}$ everywhere if the list is empty).

Contracting $G$ toward $k$ vertices makes at most $n - k$ steps (none if $k \ge n$), where $n$ is the number of vertices of $G$, and stops early once no edge remains. Each step draws one edge occurrence $(a, b)$ uniformly at random and [contracts](../karger-s-algorithm/contract.md) along it: $b$ leaves the vertex list, $b$ is replaced by $a$ in every edge, and the edges whose endpoints became equal are deleted. The result is a multigraph $H$ together with the map $f : V \to V$ composed of the renamings $b \mapsto a$; a coloring $Y$ of $H$ is pulled back to the coloring $Y \circ f$ of $G$.

**FastCut** sends a valid multigraph $G$ with $n$ vertices to a probability distribution on colorings, by recursion on $n$:

- if $G$ has no edges, it returns the terminal coloring of $G$ with probability one;
- otherwise, if $n < 7$, it contracts $G$ toward $2$ vertices and returns the pull-back of the terminal coloring of the result;
- otherwise, with $t = \lceil 1 + n/\sqrt{2}\, \rceil$, it runs two independent branches, each of which contracts $G$ toward $t$ vertices, runs FastCut on the result and pulls the returned coloring back to $G$; it returns the branch coloring of smaller weight $c_G$, and the first branch's coloring when the two weights are equal.

## Sources

- D. R. Karger and C. Stein, "A New Approach to the Minimum Cut Problem", Journal of the ACM 43(4), 1996, Section 4 (Algorithm Recursive-Contract, Lemmas 4.1 and 4.3).
