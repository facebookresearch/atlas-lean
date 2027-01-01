# Consistent filterings are covers of the violated triangles

Let $G = (V, E)$ be a finite graph, and let $d$ and $r$ be real-valued functions on the unordered pairs of vertices, the length and the reward. A [violated triangle](../../../../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/is-violated-triangle.md) is a set of three pairwise adjacent vertices $u, v, w$ with $d(\{u,w\}) + d(\{w,v\}) < d(\{u,v\})$ for some naming of the three. Let $\bar\Delta$ be the set of violated triangles.

For an unordered pair $e$ of vertices, let $S_e \subseteq \bar\Delta$ be the set of violated triangles that contain two distinct vertices forming $e$. These are the sets of the [set-cover instance of ConsT](../../cons-tcover.md); the pairs $e$ need not be edges, and $S_e$ is empty when $e$ is a vertex paired with itself.

**Theorem.** For every set $F$ of unordered pairs of vertices, the sets $S_e$ with $e \in F$ cover $\bar\Delta$ if and only if $E \setminus F$ is a [$2$-consistent edge set](../../../../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/is-consistent-edge-set.md) of $G$: for every $e \in E \setminus F$, every path of at most two edges of $E \setminus F$ joining the endpoints of $e$ has total length at least $d(e)$.

So removing a set of edges leaves a consistent graph exactly when the corresponding sets cover the violated triangles. If $G$ has no violated triangle, every $F$ qualifies, the empty set included. The signs of $d$ and $r$ play no role, and $r$ does not occur in the statement.

## Sources

- G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller, C. Kingsford, "Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for Molecular Biology 8:8 (2013), the set-cover algorithm, <https://doi.org/10.1186/1748-7188-8-8>, PMCID PMC3655033.
