# Chudnovsky–Cornuéjols–Liu–Seymour–Vušković polynomial Berge graph recognition

A graph is Berge if it has no induced odd cycle of length at least five and no complement of one. Chudnovsky, Cornuéjols, Liu, Seymour and Vušković test this in $O(n^9)$ time; with the strong perfect graph theorem this recognizes perfect graphs in polynomial time.

**Theorem (Chudnovsky, Cornuéjols, Liu, Seymour and Vušković, 2005).** Let $G$ be a finite simple graph with $n = |V(G)| \ge 1$ vertices. A *hole* of $G$ is an induced subgraph that is a cycle of length at least $4$, and an *antihole* is an induced subgraph whose complement is a cycle of length at least $4$; a hole or antihole is *odd* if it has an odd number of vertices. $G$ is *Berge* if it has neither an odd hole nor an odd antihole. There is a deterministic algorithm that, given $G$, decides whether $G$ is Berge in time

$$
O(n^9).
$$

Consequently, since a graph is perfect if and only if it is Berge (the strong perfect graph theorem of Chudnovsky, Robertson, Seymour and Thomas), it can be decided in time $O(n^9)$ whether a given graph is perfect.

## Expansion

The algorithm first tests in polynomial time for a list of "easily detectable" configurations (pyramids, jewels and related induced subgraphs) whose presence certifies that $G$ is not Berge. If none is present, it guesses polynomially many candidate sets $X$, so that for some guess $X$ "cleans" a shortest odd hole $C$: no vertex outside $C$ with many neighbours on $C$ survives in $G \setminus X$. A shortest odd hole all of whose major vertices are removed is then found by a shortest-path computation between pairs of its vertices. Running this for $G$ and for its complement $\overline{G}$ decides Berge-ness; the bound $O(n^9)$ comes from the number of guesses times the cost per guess.

The perfect-graph corollary needs only the strong perfect graph theorem, used as a black box; the cleaning lemma and the detection of the excluded configurations are the main structural ingredients.

Key unstated prerequisites needed before this node is ready for formalization:

- Strong perfect graph theorem: a graph is perfect if and only if it contains no odd hole and no odd antihole.
- Polynomial-time detection of pyramids and jewels, whose existence implies an odd hole.
- Cleaning lemma: if $G$ has no pyramid and no jewel, polynomially many vertex sets can be generated such that one of them contains all major vertices of some shortest odd hole and no vertex of it.
- Detection of a clean shortest odd hole by shortest paths between triples of its vertices.

## Depends on

- [Perfect graph](../../../GraphTheory/graph-coloring/part-01/perfect-graphs/is-perfect.md)
- [The perfect-graph decision problem](../../../GraphTheory/graph-coloring/part-01/perfect-graphs/perfect-graph-problem.md)

## Proof depends on

- [Perfect graph](../../../GraphTheory/graph-coloring/part-01/perfect-graphs/is-perfect.md)
- [The perfect-graph decision problem](../../../GraphTheory/graph-coloring/part-01/perfect-graphs/perfect-graph-problem.md)

## Sources

- M. Chudnovsky, G. Cornuéjols, X. Liu, P. Seymour and K. Vušković, "Recognizing Berge graphs", Combinatorica 25(2) (2005), 143–186, [https://doi.org/10.1007/s00493-005-0012-8](https://doi.org/10.1007/s00493-005-0012-8) (main result: an $O(|V(G)|^9)$ algorithm testing whether $G$ is Berge, as stated in the abstract).
- M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, "The strong perfect graph theorem", Annals of Mathematics 164(1) (2006), 51–229, [https://doi.org/10.4007/annals.2006.164.51](https://doi.org/10.4007/annals.2006.164.51) (main theorem: a graph is perfect if and only if it is Berge).
