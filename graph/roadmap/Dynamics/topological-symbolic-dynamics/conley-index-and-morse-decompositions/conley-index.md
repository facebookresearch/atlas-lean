# Homotopy and homology Conley index

The Conley index of an isolated invariant set is the pointed homotopy type of the quotient of any of its index pairs by the exit set; its singular homology is the homology Conley index.

Let $\varphi : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ be a flow and let $S$ be an isolated invariant set of $\varphi$. By [Existence of index pairs](existence-of-index-pairs.md), $S$ has an index pair $(N,L)$ ([Index pair for an isolated invariant set of a flow](index-pair.md)); let $(N/L,[L])$ be its pointed quotient, as in [Index pairs of the same isolated invariant set have homotopy equivalent quotients](independence-of-the-index-pair.md).

- The *homotopy Conley index* of $S$ is the homotopy type of the pointed space $(N/L,[L])$:

$$h(S) = [(N/L,[L])].$$

By the independence theorem it does not depend on the index pair chosen.

- Fix an abelian group $G$. The *homology Conley index* of $S$ is the graded group $H_*(S) = (H_k(S))_{k \ge 0}$ with

$$H_k(S) = H_k(N/L,[L];G),$$

the $k$-th singular homology of the pointed space $(N/L,[L])$ relative to its base point, with coefficients in $G$. Since singular homology is a homotopy invariant, $H_*(S)$ depends only on $h(S)$.

The index is *trivial* if $h(S)$ is the homotopy type of a one-point space. For $S = \varnothing$ the index pair $(\varnothing,\varnothing)$ gives the one-point space $\varnothing/\varnothing = \{[\varnothing]\}$, so the empty set has trivial index and $H_k(\varnothing) = 0$ for every $k$.

## Remarks

The source's claims beyond the statement above. Moeckel (§2, p. 237) states that the homotopy index of a hyperbolic rest point of a flow on a manifold is a pointed sphere whose dimension is the dimension of the unstable manifold, so that its homology index is $G$ in that degree and $0$ in all others; for example, a saddle point in the plane has index a pointed circle. He also notes that passing from the homotopy index to the homology index loses some information.

## Depends on

- [Index pair for an isolated invariant set of a flow](index-pair.md)
- [Existence of index pairs](existence-of-index-pairs.md)
- [Index pairs of the same isolated invariant set have homotopy equivalent quotients](independence-of-the-index-pair.md)
- [Relative singular homology with coefficients](../../../Topology/algebraic-topology/homology-cohomology/singular-homology/relative-homology-with-coefficients.md)

## Proof depends on

- [Homotopy invariance of relative singular homology with coefficients](../../../Topology/algebraic-topology/homology-cohomology/singular-homology/relative-homology-coefficients-homotopy-invariance.md)

## Sources

- K. Mischaikow, "The Conley index theory: a brief introduction", in *Conley Index Theory*, Banach Center Publications 47, Institute of Mathematics, Polish Academy of Sciences, Warszawa (1999), 9–19, §5, p. 15 (the homotopy Conley index $h(S)$ as the homotopy type of $(N/L,[L])$, and the comparison with a one-point space), <http://matwbn.icm.edu.pl/ksiazki/bcp/bcp47/bcp4711.pdf>.
- R. Moeckel, "Morse decompositions and connection matrices", Ergodic Theory and Dynamical Systems 8* (1988), 227–249, §2, p. 237 (Conley homotopy index, homology index with coefficients in an abelian group, hyperbolic rest points) and p. 245 (the quotient by an empty exit set has a disjoint base point), <https://doi.org/10.1017/S0143385700009445>.
