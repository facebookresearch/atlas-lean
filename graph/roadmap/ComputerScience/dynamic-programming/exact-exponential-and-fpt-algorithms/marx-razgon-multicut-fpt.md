# Marx–Razgon FPT multicut by cutset size

Marx and Razgon proved that multicut in undirected graphs is fixed-parameter tractable parameterized by the size $p$ of the cut, for any number of terminal pairs, with running time $2^{O(p^{3})} n^{O(1)}$, by introducing random sampling of important separators; the directed version is W[1]-hard.

**Theorem (Marx and Razgon, 2014).** In *Edge Multicut* the input is a finite undirected graph $G$ (parallel edges allowed), pairs $(s_1, t_1), \dots, (s_{\ell}, t_{\ell})$ of vertices with $\ell \ge 1$ arbitrary, and an integer $p \ge 0$, and the question is whether some set $S$ of at most $p$ edges disconnects $s_i$ from $t_i$ in $G - S$ for every $i$. *Vertex Multicut* is the analogous problem for a set $S$ of at most $p$ vertices that contains no terminal, i.e. no vertex among the $s_i, t_i$ (deletable terminals are handled by attaching to each terminal a new pendant vertex that takes over its role). An instance containing a pair with $s_i = t_i$, or, for Vertex Multicut, a pair of adjacent terminals $s_i t_i$, has no solution and is rejected. There is a deterministic algorithm that, for either problem, finds such a set $S$ if one exists (and otherwise reports that none exists) in time

$$
2^{O(p^{3})} \cdot N^{O(1)},
$$

where $N$ is the input size and the constants in both $O$'s are absolute. Thus both problems are fixed-parameter tractable parameterized by $p$. By contrast, the source shows that the analogous problem on directed graphs is W[1]-hard parameterized by $p$.

## Expansion

Edge Multicut reduces to Vertex Multicut, but not by plain subdivision: subdivide each edge $e$ by a new vertex $v_e$ and make every original vertex undeletable, which in the vertex version is expressed by replacing it with $p + 1$ pairwise nonadjacent twins having the same neighbourhood (or by declaring it a terminal-like undeletable vertex); then vertex cuts of size at most $p$ consist of subdivision vertices and correspond exactly to edge cuts of $G$. (Without this, deleting an original vertex such as the centre of a star could cut many demand paths at cost one.)

The central new tool is *random sampling of important separators*: one randomly selects a set $Z$ of vertices such that, with probability depending only on $p$, $Z$ contains all vertices of the shadow of some solution (the vertices separated from all terminals by it) and is disjoint from that solution; the vertices of $Z$ are then removed by the torso operation without destroying a solution, producing an instance in which some solution is *shadowless*, meaning every vertex is reachable in $G - S$ from some terminal. For a shadowless solution every component of $G - S$ contains a terminal, and this structure is exploited by further reductions and branching on important separators until the instance is solved. The random choices are derandomized with splitters, giving a deterministic algorithm with the same form of running time. The sampling uses that there are at most $4^{p}$ important $(X, Y)$-separators of size at most $p$, a bound due to Chen, Liu and Lu, enumerable with polynomial time per separator.

Key unstated prerequisites needed before this node is ready for formalization:

- Important separators and the bound $4^{p}$ on the number of important separators of size at most $p$ (Chen, Liu and Lu), with polynomial-time enumeration per separator.
- The random sampling lemma with probability $2^{-O(p^{3})}$-type bounds, as in the source.
- The torso operation and its correctness for solutions avoiding $Z$.
- The edge-to-vertex reduction with undeletable original vertices, and splitters for derandomization.

## Depends on

None.

## Proof depends on

- [Menger's theorem for vertex cuts and internally disjoint paths](../../../GraphTheory/paths-cycles-connectivity/menger-s-theorem/menger-vertex-max-min.md)
- [Menger's theorem for edge cuts and edge-disjoint paths](../../../GraphTheory/paths-cycles-connectivity/menger-s-theorem/menger-edge-max-min.md)
- [Marx's important separators and FPT multiway cut](marx-important-separators.md)

## Sources

- D. Marx and I. Razgon, "Fixed-parameter tractability of multicut parameterized by the size of the cutset", SIAM Journal on Computing 43(2) (2014), 355–388, [https://doi.org/10.1137/110855247](https://doi.org/10.1137/110855247) (Theorem 1.1: Edge and Vertex Multicut solvable in time $2^{O(p^{3})} n^{O(1)}$; the W[1]-hardness of the directed version and the random sampling of important separators in the body).
- J. Chen, Y. Liu and S. Lu, "An improved parameterized algorithm for the minimum node multiway cut problem", Algorithmica 55(1) (2009), 1–13, [https://doi.org/10.1007/s00453-007-9130-6](https://doi.org/10.1007/s00453-007-9130-6) (the $4^{k}$ bound on the number of important separators of size at most $k$).
