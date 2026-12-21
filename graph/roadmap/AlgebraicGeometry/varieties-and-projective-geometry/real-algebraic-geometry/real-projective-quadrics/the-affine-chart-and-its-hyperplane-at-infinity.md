# A real quadric and its hyperplane at infinity

Use coordinates $[t:x:y]$ in $\mathbb{RP}^{p+q}$, where $x\in\mathbb R^p$, $y\in\mathbb R^q$, $p\ge 1$ and $q\ge 0$. In the chart $t=1$ consider $U=\{(x,y):\|x\|^2-\|y\|^2=1\}$. Its closure in the topology of real projective space is

$$
K=\{[t:x:y]:\|x\|^2=t^2+\|y\|^2\}.
$$

The hyperplane $t=0$ is part of the data. It cuts out $F=K\setminus U$, the part at infinity, not a manifold boundary.

- $U$ and $K$ are smooth manifolds of dimension $p+q-1$. For $q=0$ the section $F$ is empty; for $q\ge1$ it is a smooth manifold of dimension $p+q-2$, a projective copy of the compact quadric for $(p,q-1)$.
- Write $A=U\cap\{y=0\}$, a sphere of dimension $p-1$. There are strong deformation retractions of $U$ onto $A$ and of $K\setminus A$ onto $F$. For $q\ge1$, the intersection $U\setminus A$ is homotopy equivalent to $S^{p-1}\times S^{q-1}$.
- The map $\pi:S^{p-1}\times S^q\to K$ taking $(u,(t,v))$ to $[t:u:v]$ is a double covering. Its fibres are simultaneous antipodal pairs. If $p=1$ or $q=0$, $K$ is orientable; in the other cases its orientability is equivalent to $p+q$ being odd.

For $p\ge2$ and $q\ge1$, Davis’s sphere-bundle model identifies $K$ with the unit sphere bundle of the direct sum of $q+1$ copies of the tautological real line over $\mathbb{RP}^{p-1}$. His cohomology calculation for the quotient also describes $\pi^*$ over $\mathbb Q$. Put $d_1=p-1$ and $d_2=q$, and let $a_i$ be the pullback of a top-degree generator from the **$i$-th sphere factor**, even when $d_1=d_2$. Then $\pi^*$ identifies $H^*(K;\mathbb Q)$ with the span of the monomials $\prod_{i\in I}a_i$ for $I\subseteq\{1,2\}$ with $\sum_{i\in I}(d_i+1)$ even. The empty product is included.

## Expansion

Separate the affine chart, its compactification, the attachment at infinity and the normal line of the hyperplane section. Distinguish orientation of the compact quadric from a choice of sides of its section; keep the chosen hyperplane in each statement.

## Depends on

- [Projective space as lines](../../degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md)
- [The sphere modulo antipodes](../../../../Topology/continua-infinite-dimensional/topology-of-infinite-dimensional-banach-and-hilb/projective-hilbert-space.md)
- [Homotopy of continuous maps](../../../../Topology/algebraic-topology/homotopy-theory/homotopy.md)
- [Singular cohomology with coefficients](../../../../Topology/algebraic-topology/homology-cohomology/singular-cohomology-coefficients.md)

## Proof depends on

- [Rescaling a projective representative](../../tangent-spaces-multiplicities-and-jets/multiplicity-of-a-hypersurface-at-a-point/mk-smul-eq.md)
- [Normalising a nonzero coordinate](../../../../NumberTheory/heights-mahler-measure/projective-northcott/exists-rep-apply-eq-one-of-ne-zero.md)
- [Continuity on a quotient](../../../../Topology/topological-spaces/inducing-maps-embeddings-and-quotient-maps/quotient-map-universal-property.md)
- [Compact subsets of Hausdorff spaces are closed](../../../../Topology/general-topology/hausdorff-separation/compact-in-hausdorff-closed.md)

## Sources

- The strong deformation retractions of $U$ onto $A$ and of $K\setminus A$ onto $F$ are posed as an exercise in Frédéric Paulin’s [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=287), ENS 2006–07, E.164, IV(1)(a) and IV(3)(a), p. 287.
- Donald M. Davis, [*Projective product spaces*](https://arxiv.org/pdf/0908.0525v2), arXiv:0908.0525v2, §1, (1.1), p. 1 (sphere bundle), and Theorem 2.8, p. 4 (image of the quotient pullback); published in *Journal of Topology* 3(2) (2010), 265–279. The claims from Davis concern the unmarked quotient and positive-dimensional sphere factors.
