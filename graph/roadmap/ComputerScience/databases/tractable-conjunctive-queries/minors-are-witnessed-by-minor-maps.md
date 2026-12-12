# Minors are witnessed by minor maps

Let $H$ and $G$ be finite simple graphs. Then $H$ is a minor of $G$, that is, $H$ is isomorphic to a graph obtained
from a subgraph of $G$ by contracting edges, if and only if there is a [minor map](minor-maps.md) from $H$ to $G$. If
moreover $G$ is connected, $H$ has at least one vertex and $H$ is a minor of $G$, then there is an onto minor map from
$H$ to $G$.

Neither source states the hypothesis that $H$ has a vertex; without it the claim fails for the graph with no vertices,
whose only minor map is empty.

## Depends on

- [Minor maps](minor-maps.md)
- [Graph minor relation](../../../GraphTheory/planar-graphs-and-minors/graph-minors/is-minor.md)

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Lemma 23.4 (p. 194), left there as an exercise.
- M. Grohe, "The complexity of homomorphism and constraint satisfaction problems seen from the other side", *Journal of the ACM* 54(1), Article 1, 2007; author's copy dated 8 September 2006, archived at <https://web.archive.org/web/20070621145327/http://www2.informatik.hu-berlin.de/~grohe/pub/gro07.pdf>, Section 2.3, where both statements are said to be easy to see.
