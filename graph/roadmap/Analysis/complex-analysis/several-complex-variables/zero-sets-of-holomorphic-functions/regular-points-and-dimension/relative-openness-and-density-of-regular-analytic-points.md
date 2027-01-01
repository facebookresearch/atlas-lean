# Relative openness and density of regular analytic points

Let $U\subseteq\mathbb C^n$ be open and $X$ a nonempty analytic subvariety of $U$. The regular locus $X_{\rm reg}$ is relatively open in $X$, nonempty, and dense in $X$.

Every ambient neighborhood of every point of $X$ contains a nonempty holomorphic graph patch of $X$. The point itself need not be regular, and the dimension of the graph may vary from one patch to another.

## Depends on

- [Complex analytic subvariety of an open set](analytic-subvariety-of-an-open-set.md)
- [Regular and singular points of a complex analytic subvariety](regular-point-as-a-holomorphic-graph.md): a single graph chart gives regularity at every point of $X$ in its open product.
- [Subspace topology](../../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)

## Proof depends on

- [Graph patch descent for a proper analytic germ](graph-patch-descent-for-a-proper-analytic-germ.md): in a ball meeting $X$ but not contained in it, reduce the ambient dimension by one. A ball contained in $X$ is already a graph with no dependent coordinates, including in dimension zero.
- [Fréchet derivative of a composition](../../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): if induction in the base of the graph $w=g(z)$ gives $z=(u,h(u))$, the lifted graph has holomorphic dependent coordinates $(h(u),g(u,h(u)))$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §6.5, Lemma 6.5.10 and its induction proof, p. 187; relative openness immediately after Definition 6.5.5, p. 185 (not read; unverified).
