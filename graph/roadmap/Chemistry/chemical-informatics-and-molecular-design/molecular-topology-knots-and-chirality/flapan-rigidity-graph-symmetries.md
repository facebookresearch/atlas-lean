# Flapan Rigidity Theorem for 3-Connected Graph Symmetries

Any automorphism of a 3-connected graph that is induced by a homeomorphism of some spatial embedding is induced by a finite-order homeomorphism of the 3-sphere for some possibly different embedding, with the same orientation character.

Let $G$ be a finite simple $3$-connected graph, so $G$ has at least four vertices and stays connected after deleting any one or two vertices. Let $\Gamma \subset S^3$ be a tame embedding of $G$, and let $\varphi \in \mathrm{Aut}(G)$ be an automorphism that is induced by a homeomorphism $h$ of $S^3$ with $h(\Gamma) = \Gamma$, meaning that $h$ maps each vertex $v$ of $\Gamma$ to $\varphi(v)$ and each edge joining $u$ and $v$ to the edge joining $\varphi(u)$ and $\varphi(v)$.

**Theorem.** Under these hypotheses there is a tame embedding $\Delta$ of $G$ in $S^3$ and a homeomorphism $f$ of $S^3$ of finite order with $f(\Delta) = \Delta$ that induces $\varphi$ on $\Delta$. Moreover $f$ can be chosen orientation-reversing if and only if $h$ is orientation-reversing.

In particular, if a $3$-connected molecular graph has a topologically achiral embedding, then some embedding of it is achiral by an orientation-reversing homeomorphism of finite order, that is, by a rigid symmetry such as a reflection or rotary reflection after a change of geometry.

## Context

The theorem separates topological achirality from geometric achirality for polycyclic molecules: a topologically achiral 3-connected framework always admits some rigidly achiral presentation, although the given embedding, as for rubber-glove type molecules, may admit no finite-order achirality symmetry. The 3-connectivity hypothesis cannot be dropped.

## Depends on

None.

## Proof depends on

None.

## Expansion

One replaces $\Gamma$ by a neighborhood complement and decomposes it along essential spheres, disks and tori. On hyperbolic pieces, Mostow rigidity replaces the restriction of $h$ by an isometry of finite order; on Seifert fibered and composing pieces one re-embeds the graph by untangling local knots in edges and replacing them symmetrically so that the induced map becomes periodic. Three-connectivity guarantees that the automorphism is determined by its action on vertices and edges and that no separating sphere meets the graph in only one or two points after the modifications. Finally the periodic maps on the pieces are glued to a finite-order homeomorphism of $S^3$ preserving the new embedding $\Delta$, and orientation character is tracked through the construction. Prerequisites are the sphere and torus decompositions of graph exteriors, Thurston's hyperbolization with Mostow rigidity, the classification of periodic maps of Seifert fibered spaces, and a re-embedding lemma for edge-local knots.

## Sources

- [E. Flapan, Rigidity of graph symmetries in the 3-sphere, Journal of Knot Theory and Its Ramifications 4 (1995) 373-388](https://doi.org/10.1142/S0218216595000181)
