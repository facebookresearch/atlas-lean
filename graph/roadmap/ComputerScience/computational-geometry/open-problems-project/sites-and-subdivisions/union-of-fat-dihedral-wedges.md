# The union of fat dihedral wedges has at most nearly quadratic complexity

A *dihedral wedge* in $\mathbb{R}^3$ is the intersection of two half-spaces whose boundary consists of a line, its *edge*, and two half-planes bounded by that line. For $\alpha>0$, a dihedral wedge is *$\alpha$-fat* if its dihedral angle is at least $\alpha$. The *combinatorial complexity* of a polyhedral set is the total number of its faces of all dimensions.

**Theorem (Pach, Safruti and Sharir).** For every $\alpha>0$ and $\varepsilon>0$, the combinatorial complexity of the union of $n$ $\alpha$-fat dihedral wedges in $\mathbb{R}^3$ is $O(n^{2+\varepsilon})$, where the constant of proportionality depends on $\alpha$ and $\varepsilon$.

Dihedral wedges are unbounded. The bound enters the proof of [the bound for fat tetrahedra](union-of-fat-tetrahedra.md).

## Depends on

None.

## Proof depends on

None.

## Expansion

The source proves the theorem in three steps. A *special cube* of a family of convex polyhedra is the intersection of three of its members that is disjoint from every other member and has the combinatorial structure of a cube, each of the three contributing two opposite faces (Definition 1.5). Theorem 1.6, proved in Section 7, bounds the vertices of the union by special cubes: for a family of $n$ convex polyhedra, each with a bounded number of faces, if any $m$ members determine $O(m^{\gamma})$ special cubes for some $\gamma>2$, then the boundary of the union has $O(n^{\gamma})$ vertices. Section 2 replaces the wedges by canonical wedges, from a bounded number of families, without decreasing the number of special cubes (Lemmas 2.1 to 2.3), and Section 3 proves that the canonical wedges determine $O(n^{2+\varepsilon})$ special cubes (Theorem 2.4). A complete expansion adds a page for each of these steps.

## Remarks

The source's claims beyond the statement above. Section 1, after Theorems 1.2 to 1.4: “All of these results are nearly tight in the worst case. That is, an $\Omega(n^2)$ lower bound can be easily established in each of these cases.” The source gives no construction for this. Theorem 1.4: “Let $\lambda > 1$, $\varepsilon > 0$. The combinatorial complexity of the union of any family of $n$ cubes in 3-space, whose edge lengths differ only by a factor of at most $\lambda$, is $O(n^{2+\varepsilon})$.” [The bound for cubes of arbitrary sizes and orientations](union-of-cubes-of-arbitrary-sizes.md) extends it.

## Sources

- J. Pach, I. Safruti and M. Sharir, “The union of congruent cubes in three dimensions”, *Discrete & Computational Geometry* 30 (2003), 133–160, doi:[10.1007/s00454-003-2928-3](https://doi.org/10.1007/s00454-003-2928-3): Section 1 (the combinatorial complexity of a polyhedral set, p. 133; Definition 1.1, pp. 134–135; Theorems 1.2 and 1.4 and the remark after them, and Definition 1.5, p. 135; Theorem 1.6, p. 136), Section 2 (Lemmas 2.1 to 2.3 and Theorem 2.4, pp. 137–139), Section 3 (pp. 139–145) and Section 7 (pp. 155–159).
