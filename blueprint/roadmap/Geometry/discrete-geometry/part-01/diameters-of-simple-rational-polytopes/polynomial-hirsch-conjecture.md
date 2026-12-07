# The polynomial Hirsch conjecture

For a convex polytope $P$, write $f(P)$ for its number of facets and $D(P)$ for the diameter of its ordinary vertex–edge graph. Distinct vertices are adjacent when they share an edge; distance is the minimum number of edges on a path. Thus $D(P)$ is the largest of these distances over all vertex pairs.

**Polynomial Hirsch conjecture (Santos, Conjecture 1.3).** There exists a single polynomial $p$ such that $D(P)\le p(f(P))$ for every polytope $P$. The same $p$ must work in every dimension. A polynomial bound for each fixed dimension, such as the fixed-dimension linear bound Santos cites, does not by itself give such a uniform bound.

## Depends on

- [Ordinary graph of a convex polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/graph.md)
- [Counting faces of each dimension](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/face-number.md)
- [Dimension of a convex polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/dim.md)

## Remarks

The polynomial question is weaker than the original linear Hirsch bound. Santos's counterexample to that linear bound does not by itself decide the polynomial question. Santos notes that for fixed dimension and facet count the maximum diameter is attained by a simple polytope (Section 1). A counterexample among simple rational polytopes is in particular a counterexample to a proposed bound for all polytopes. [From diameter growth to a polynomial Hirsch counterexample](from-diameter-growth-to-a-hirsch-counterexample.md) explains that deduction, separately from the proposed construction of a family with superpolynomial diameters.

## Sources

- F. Santos, “A counterexample to the Hirsch conjecture,” *Annals of Mathematics* (2) 176 (2012), 383–412, Section 1, especially Lemma 1.1 and Conjecture 1.3. <https://doi.org/10.4007/annals.2012.176.1.7>. Locators are those of [arXiv:1006.2814v3](https://arxiv.org/abs/1006.2814v3).
