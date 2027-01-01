# Closed conjugacy classes in the full polynomial automorphism group of the complex plane

Let $G=\operatorname{Aut}(\mathbb A^2_{\mathbb C})$: its elements are pairs $f=(f_1,f_2)$ of complex polynomials in $X,Y$ whose maps admit polynomial inverses. There is no determinant-one restriction. Set $\deg f=\max(\deg f_1,\deg f_2)$. For $m\ge1$, the stage $G_{\le m}$ consists of elements of degree at most $m$, with the relative Zariski topology from the affine space of coefficient pairs of that degree bound. In the **ind-Zariski topology** on $G$, a subset $S$ is closed precisely when $S\cap G_{\le m}$ is closed in $G_{\le m}$ for every $m$.

For $f\in G$, its pullback is the linear operator $f^*$ on $\mathbb C[X,Y]$ defined by $f^*(r)=r\circ f$. Call $f$ **semisimple** if the polynomial ring, as a complex vector space, has a basis of eigenvectors of $f^*$.

**Furter–Maubach, Main Theorem.** For every $f\in G$, the conjugacy class $\{h\circ f\circ h^{-1}:h\in G\}$ is closed in $G$ if and only if $f$ is semisimple. Equivalently, the class is closed exactly when $f$ is conjugate in $G$ to $(X,Y)\mapsto(aX,bY)$ for some $a,b\in\mathbb C^\times$.

## Depends on

- [Regular functions](../../polynomial-maps-between-affine-spaces/regular-function.md): an element of $G$ and its inverse are regular functions from $\mathbb C^2$ to $\mathbb C^2$.
- [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md), for the conjugate $h\circ f\circ h^{-1}$, for a polynomial inverse (composition is the identity both ways) and for $f^*(r)=r\circ f$.
- [Orbit of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/orbit.md) gives the conjugacy class when $G$ acts on itself by conjugation.
- [Zariski Closure](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tangent-spaces-multiplicities-and-jets/affine-tangent/zariski-closure.md) gives closure in the affine coefficient space; equip each $G_{\le m}$ with the [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md), so the class is closed in $G$ precisely when its intersection with each stage is a [Closed set](../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md) there.
- Apply [Eigenvector of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md) to $f^*$: semisimplicity requires a [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md) of eigenvectors that spans $\mathbb C[X,Y]$, so every polynomial is a finite linear combination of members of that family.

## Proof depends on

- Proposition 2.3 bounds the degree of a diagonalizing conjugation for a semisimple map, and Lemma 2.6 uses the bound to keep every limit of its conjugates within a fixed degree stage semisimple.
- For a diagonal limit, Lemma 3.2 recovers the unordered eigenvalue pair when neither limit eigenvalue is $1$; if one is $1$, the final proof instead uses Lemma 3.1 and the unchanged Jacobian determinant, invoking Lemma 3.4 when the other eigenvalue is a root of unity.
- In the converse direction, two coordinate rescalings specialize a triangular representative first to an affine map and then to a diagonal one.
- For a nontriangularizable representative, the fixed-point theorem of Friedland and Milnor, as recalled in the proof, allows a fixed point to be placed at the origin, where scalar rescaling specializes the map to its linear part and linear conjugacy closure then gives a semisimple map.

## Expansion

Relate the eigenbasis criterion on the coordinate ring to diagonalization by a polynomial change of coordinates, and test closedness against the relative topology in each degree stage.

## Related results

- [When a special plane automorphism has a closed conjugacy class](https://github.com/facebookresearch/atlas-lean/blob/6fda09d7c76d510668f1f4a5a953953d3cc7b518/graph/roadmap/Algebra/polynomials/polynomial-automorphisms-of-the-plane/closed-conjugacy-classes-of-special-plane-maps/criterion-for-a-closed-special-conjugacy-class.md) concerns conjugation by determinant-one automorphisms, not by all of $G$.
- [Conjugacy of strictly triangular automorphisms of the polynomial plane](https://github.com/facebookresearch/atlas-lean/blob/d3a2b0bbd4e23aab62047087c58d1905db5669fc/graph/roadmap/Algebra/polynomials/polynomial-automorphisms-of-the-plane/strict-triangular-conjugacy-on-the-polynomial-plane.md) distinguishes possible normal forms in a triangular setting rather than characterizing closed classes in $G$.

## Sources

- Jean-Philippe Furter and Stefan Maubach, [*A characterization of semisimple plane polynomial automorphisms*](https://doi.org/10.1016/j.jpaa.2009.06.004), *Journal of Pure and Applied Algebra* **214** (2010), no. 5, 574–583; Zbl 1196.14056. Locators in [arXiv:0804.2157v2](https://arxiv.org/abs/0804.2157v2): pp. 1–2 for the group, degree filtration and Main Theorem; §2.5, Proposition 2.3 and Lemma 2.6 on pp. 9–10; Lemmas 3.1, 3.2 and 3.4 on pp. 11–13; the proof of the Main Theorem on p. 14.
