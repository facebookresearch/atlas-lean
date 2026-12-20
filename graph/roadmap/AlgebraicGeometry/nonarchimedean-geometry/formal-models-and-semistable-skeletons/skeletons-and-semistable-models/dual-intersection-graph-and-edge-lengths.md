# Dual intersection graph and edge lengths of a semistable model

The dual intersection graph $G(\mathcal{X})$ of a semistable curve model $\mathcal{X}$ has vertices for irreducible components of $\mathcal{X}_s$, edges for nodes weighted by logarithmic thickness $v(\varpi_e) > 0$, and vertex genera $g(v)$.

Let $\mathcal{X}$ be a semistable model over $R = K^\circ$ of a smooth proper connected curve $X/K$ (possibly with marked points $D \subset X(K)$). The **dual intersection graph** $G(\mathcal{X}) = (V, E, \ell, g)$ is the finite weighted multigraph (allowing loops and parallel edges) defined by:

1. **Vertices:** $V$ is the finite set of irreducible components $C_v$ of the special fiber $\mathcal{X}_s$.
2. **Edges:** $E$ is the finite set of singular points (ordinary double points / nodes) of $\mathcal{X}_s$; an edge $e \in E$ connects the vertices $v, w \in V$ of the two local branches passing through $e$ (forming a loop at $v$ when both branches lie on the same component $C_v$).
3. **Edge lengths:** each edge $e \in E$ with local formal equation $xy = \varpi_e$ ($0 < |\varpi_e| < 1$) is assigned the positive real length $\ell(e) = v(\varpi_e) = -\log|\varpi_e| > 0$.
4. **Vertex genera:** each vertex $v \in V$ carries the non-negative integer genus $g(v) = g(\widetilde{C}_v)$ of the normalization $\widetilde{C}_v$ of $C_v$.

When marked points $D \subset X(K)$ are present, each $p \in D$ contributes an infinite half-open ray (leg) attached to the vertex $v$ whose component contains $\operatorname{red}_{\mathcal{X}}(p)$.

## Depends on

- [Non-Archimedean open annulus, modulus, and canonical skeleton](nonarchimedean-open-annulus-and-modulus.md)
- [Semistable model of a smooth algebraic curve](semistable-model-of-a-curve.md)

## Proof depends on

None.

## Sources

- Matthew Baker, Sam Payne, and Joseph Rabinoff, *Nonarchimedean geometry, tropicalization, and metrics on curves*, Algebraic Geometry 3 (2016), no. 1, 63–105 ([doi:10.14231/AG-2016-004](https://doi.org/10.14231/AG-2016-004)), Section 3.2 and Section 4.9, pp. 73–74 and 85–87.
- Matthew Baker, *Specialization of linear systems from curves to graphs*, Algebra & Number Theory 2 (2008), no. 6, 613–653 ([doi:10.2140/ant.2008.2.613](https://doi.org/10.2140/ant.2008.2.613)), Section 2, pp. 621–624.
- Qing Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford Graduate Texts in Mathematics 6, Oxford University Press, 2002 ([doi:10.1093/oso/9780198502845.001.0001](https://doi.org/10.1093/oso/9780198502845.001.0001)), Section 10.1.3, pp. 466–468.
