# Simon's theorem on topological chirality of labeled molecular $K_5$ and $K_{3,3}$ graphs

Every tame spatial embedding of $K_5$ or $K_{3,3}$ with distinctly labeled vertices is topologically chiral: no orientation-reversing homeomorphism of $S^3$ maps it to itself fixing every vertex, because Simon's integer invariant is always odd.

A *spatial graph* is a tame (piecewise-linear) embedding $f:\Gamma\to S^3$ of a finite graph, viewed as a $1$-complex; embeddings in $\mathbb R^3$ are included via $\mathbb R^3\subset S^3$, and the notion below does not change if $S^3$ is replaced by $\mathbb R^3$. A spatial graph $f(\Gamma)$ whose vertices carry pairwise distinct labels is *topologically achiral* if there is an orientation-reversing homeomorphism $h:S^3\to S^3$ with $h(f(\Gamma))=f(\Gamma)$ and $h(f(v))=f(v)$ for every vertex $v$; otherwise it is *topologically chiral*. Since $K_5$ and $K_{3,3}$ are simple, such an $h$ maps each edge onto itself preserving its orientation. This parallels [chirality of knots](../../../Topology/knot-theory/knots-links-and-ambient-isotopy/chiral.md), where $h$ must preserve a single embedded circle.

**Theorem.** Let $\Gamma$ be $K_5$ or $K_{3,3}$ with pairwise distinct vertex labels. Then every tame embedding of $\Gamma$ in $S^3$, or in $\mathbb R^3$, is topologically chiral.

## Context

Research-level topology motivated by stereochemistry. Simon's theorem shows that molecules whose bond graphs contain these Kuratowski graphs with distinguishable atoms, such as molecular Möbius ladders with three rungs, cannot be converted into their mirror images even under deformations far more flexible than rigid motions.

## Depends on

- [Chiral knot](../../../Topology/knot-theory/knots-links-and-ambient-isotopy/chiral.md)

## Proof depends on

None.

## Expansion

Fix orientations of the edges of $\Gamma$. For an embedding $f$ and a regular projection, let $\ell(x,y)$ be the sum of the signs of the crossings between the images of two disjoint edges $x,y$. There is a sign function $\epsilon$ on unordered pairs of disjoint edges of $\Gamma$ (Simon; reformulated by Taniyama via the Wu invariant) such that $L(f)=\sum_{\{x,y\}}\epsilon(x,y)\,\ell(x,y)$ is unchanged by Reidemeister moves of spatial graphs, hence an ambient isotopy invariant, and changes by $\pm2$ under a crossing change between disjoint edges; since some embedding has $L=\pm1$ (one crossing between disjoint edges) and any two embeddings are related by crossing changes and isotopy, $L(f)$ is always odd. A mirror reflection negates every crossing sign, so $L(r\circ f)=-L(f)$; an orientation-reversing $h$ is a reflection composed with an orientation-preserving homeomorphism, which is isotopic to the identity, and $h\circ f$ agrees with $f$ up to reparametrization of edges fixing vertices when $h$ fixes every vertex, so $L(f)=-L(f)$, contradicting oddness. Missing prerequisites on the graph: tame spatial graphs and their Reidemeister moves, crossing-change connectivity of embeddings, the Simon–Wu invariant with its sign function, and isotopy of orientation-preserving homeomorphisms of $S^3$ to the identity.

## Sources

- Jonathan Simon, *Topological chirality of certain molecules*, Topology 25 (1986), no. 2, 229–235. <https://doi.org/10.1016/0040-9383(86)90041-8>
- Erica Flapan, *When Topology Meets Chemistry*, Cambridge University Press, 2000. <https://doi.org/10.1017/cbo9780511626272>
