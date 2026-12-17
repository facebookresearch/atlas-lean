# Tangential restriction of the barred derivative to a complex hyperplane

Let $U\subseteq\mathbb C^n$ be open, let $L$ be a complex affine hyperplane, and let $\iota:U\cap L\hookrightarrow U$ be the inclusion. For every smooth $(p,q)$-form $\Phi$ on $U$, with $0\le p,q\le n$, one has

$$\iota^*(\bar\partial_U\Phi)=\bar\partial_{U\cap L}(\iota^*\Phi).$$

On the right the derivative is intrinsic to the open subset $U\cap L$ of $L$. In affine complex coordinates with $L=\{z_n=0\}$, restriction sets $z_n=0$ in each coefficient and discards each term containing $dz_n$ or $d\bar z_n$. Thus if $\bar\partial_U\Phi=\Psi$, the tangential restriction of $\Phi$ solves the barred equation with right-hand side $\iota^*\Psi$. No closedness of $\Phi$ or connectedness of the section is required.

## Depends on

- [Linear map](../../../../Algebra/modules/linear-map.md): a complex affine hyperplane is a level set of a nonzero complex-linear functional; a translation and a complex-linear choice of basis put it in the displayed coordinates.
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md): the slice is open in the hyperplane, not generally open in the ambient space.
- [Dolbeault complex and cohomology](../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md): the barred exterior derivative takes the part of $d\Phi$ of type $(p,q+1)$. A form with a degree exceeding the dimension of its space is zero.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): smooth coefficient functions are differentiated in their real coordinates.

## Proof depends on

- [Coordinate Wedge](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/differential-forms-up-to-a-smooth-boundary/coordinate-wedge.md): write a term as $h\,dz_I\wedge d\bar z_J$, with increasing lists $I,J$. If either list contains $n$, restriction kills the term. Differentiating it before restriction cannot remove that normal differential: the coordinate covectors are constant, and every surviving differentiated term still contains it.
- [Evaluating an exterior derivative on fixed vectors](../../../calculus-in-normed-spaces/exterior-derivative-on-fixed-vectors.md): for a tangential term the barred derivative sums $(\partial h/\partial\bar z_j)\,d\bar z_j\wedge dz_I\wedge d\bar z_J$. The $j=n$ summand is killed on restriction. For each $j<n$, the remaining wedge is exactly the wedge on the slice in the same order, including the case where a repeated covector makes it zero.
- [Bar Deriv Along comp clm](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-comp-clm.md): in these coordinates the inclusion is $z^\prime\mapsto(z^\prime,0)$. Its differential takes the $j$-th coordinate vector on the slice to the same ambient vector. For $j<n$, the chain rule therefore identifies $\partial_{\bar z_j}(h\circ\iota)$ with $(\partial_{\bar z_j}h)\circ\iota$. This identifies the coefficients of all the remaining terms. Translation in the affine coordinate choice does not change the differential.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=149), v4.5 (December 9, 2026), §4.5, proof of Corollary 4.5.4, printed p. 149. The proof uses this identity to restrict a primitive; the verification for arbitrary bidegree is posed as an exercise in Exercise 4.5.6 on the same page. See pp. 146–147 for affine coordinates and restriction of forms, and §4.4, Definition 4.4.1, p. 138 for the coordinate formula.
