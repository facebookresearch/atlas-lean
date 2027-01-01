# Optimal consistent filterings are minimum-weight triangle covers

Let $G = (V, E)$ be a finite graph, and let $d$ and $r$ be real-valued functions on the unordered pairs of vertices, the length and the reward, with no condition on their signs. A [violated triangle](../../../../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/is-violated-triangle.md) is a set of three pairwise adjacent vertices $u, v, w$ with $d(\{u,w\}) + d(\{w,v\}) < d(\{u,v\})$ for some naming of the three. Let $\bar\Delta$ be the set of violated triangles. For an unordered pair $e$ of vertices, let $S_e \subseteq \bar\Delta$ be the set of violated triangles that contain two distinct vertices forming $e$, with weight $r(e)$. These form the [set-cover instance of ConsT](../../cons-tcover.md). For a set $F$ of pairs write $r(F) = \sum_{e \in F} r(e)$.

**Theorem.** Let $F \subseteq E$. Then $E \setminus F$ is an [optimal $2$-consistent edge set](../../../../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/is-max-reward-consistent.md) of $G$, that is, a $2$-consistent edge set whose total reward is at least that of every $2$-consistent edge set of $G$, if and only if

- the sets $S_e$ with $e \in F$ cover $\bar\Delta$, and
- $r(F) \le r(F')$ for every $F' \subseteq E$ whose sets $S_e$, $e \in F'$, cover $\bar\Delta$.

So ConsT is equivalent to minimum-weight set cover: maximizing the kept reward is minimizing the removed reward. The minimum is over sets of edges of $G$ only. It rests on the fact that [consistent filterings are covers of the violated triangles](consistent-filterings-are-triangle-covers.md).

## Sources

- G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller, C. Kingsford, "Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for Molecular Biology 8:8 (2013), the set-cover algorithm, <https://doi.org/10.1186/1748-7188-8-8>, PMCID PMC3655033.
