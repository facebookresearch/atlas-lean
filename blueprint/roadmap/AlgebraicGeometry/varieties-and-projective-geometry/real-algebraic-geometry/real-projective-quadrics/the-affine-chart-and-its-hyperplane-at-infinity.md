# A real quadric and its hyperplane at infinity

In real projective space with coordinates $[t:x:y]$, take $x\in\mathbb R^p$ and $y\in\mathbb R^q$, with $p\geq1$ and $q\geq0$. Let $K$ be the quadric $\|x\|^2=t^2+\|y\|^2$, let $F=K\cap\{t=0\}$, and let $U=K\setminus F$. The form defining $K$ has signature $(p,q+1)$. We study the pair $(K,F)$ in the ordinary topology of its real points: $F$ is the part at infinity in the chosen chart, not a boundary of the manifold $K$.

The choice of hyperplane matters even if the compact manifold is already known. For $(p,q)=(2,2)$ and $(3,1)$ the two compact manifolds agree after exchanging the sphere factors below. Their sections at infinity do not: one is a one-sided torus and the other a two-sided sphere.

## Expansion

1. **Recover the affine and compact models.** In the chart $t=1$, the map $(u,z)\mapsto[1:\sqrt{1+\|z\|^2}\,u:z]$ identifies $S^{p-1}\times\mathbb R^q$ diffeomorphically with $U$. For all of $K$, normalise the equally long blocks $x$ and $(t,y)$ to unit length. This gives $(S^{p-1}\times S^q)/\{\pm1\}$, with the sign acting on both factors at once. Local sign choices give smooth inverse charts. For $q\geq1$, $F$ comes from $S^{p-1}\times S^{q-1}$ at the equator, and moving off the equator shows that $U$ is dense in $K$.
2. **Attach the points at infinity.** For $q\geq1$, the closed hemisphere gives the map $(u,w)\mapsto[\sqrt{1-\|w\|^2}:u:w]$ on $S^{p-1}\times D^q$. Its quotient is homeomorphic to $K$: on the boundary identify $(u,w)$ with $(-u,-w)$, and make no other identifications. Write $A=K\cap\{y=0\}$ for the central sphere. The open sets $U$ and $K\setminus A$ retract to $A$ and $F$, respectively. The overlap retracts to $S^{p-1}\times S^{q-1}$; its maps to the two retracts are $(u,w)\mapsto u$ and $(u,w)\mapsto[u,w]$. In affine coordinates the first retraction shrinks $z$. For the second write the unit block $(t,y)$ as $(s,\sqrt{1-s^2}\,w)$, and shrink $s$ to zero with $w$ fixed.
3. **Identify the two local sides.** Projection to $[u]\in\mathbb{RP}^{p-1}$ identifies the pair with the unit sphere bundles of $\gamma^{\oplus(q+1)}$ and its equatorial subbundle $\gamma^{\oplus q}$, where $\gamma$ is the tautological real line. For $q\geq1$, changing a unit lift changes the sign of the transverse coordinate $t$. Hence the normal line of $F$ in $K$ is the pullback of $\gamma$ to $F$. Its unit normals form the double cover $S^{p-1}\times S^{q-1}\to F$. The section at infinity is one-sided when $p,q\geq2$. If it is nonempty and one of $p,q$ equals $1$, choosing a sign in a zero-dimensional sphere factor separates the two sides.
4. **Distinguish orientation from choice of side.** For $p\geq2$, $q\geq1$, the product cover of $K$ is connected. The two antipodal degrees multiply to $(-1)^{p+q+1}$, so $K$ is orientable exactly when $p+q$ is odd. For $p,q\geq2$, the corresponding sign on the lifted equator is $(-1)^{p+q}$, so $F$ is orientable exactly when $p+q$ is even. Treat the small factors directly: for $p=1$, $K$ is $S^q$; for $q=1$, $F$ is $S^{p-1}$; and for $q=0$, $F$ is empty and $K=U$ is $S^{p-1}$. Every affine component is orientable. For the $(2,2)$ example the deck transformation of $S^1\times S^2$ negates the degree-two real cohomology generator. Pullback from the quotient is injective over the reals: if a closed form pulls back to $d\eta$, averaging $\eta$ with its transform by the deck involution gives a primitive that descends. Thus $H^2(K;\mathbb R)=0$ in this example.

## Depends on

- [Projective space as lines](../../b-zout-s-theorem/proj-space.md) gives the ambient space; here its coordinates are real.
- [The sphere modulo antipodes](../../../../Topology/continua-infinite-dimensional/topology-of-infinite-dimensional-banach-and-hilb/projective-hilbert-space.md), applied to the finite-dimensional $x$-space, describes the base of the bundles.

## Proof depends on

- [Rescaling a representative](../../multiplicity-of-a-hypersurface-at-a-point/mk-smul-eq.md) leaves its projective point fixed, so block normalisation preserves the line.
- [Setting a specified nonzero coordinate equal to one](../../../../NumberTheory/not-yet-classified/projective-northcott/exists-rep-apply-eq-one-of-ne-zero.md) gives the affine representative when $t\ne0$.
- [Continuity on a quotient](../../../../Topology/topological-spaces/inducing-maps-embeddings-and-quotient-maps/quotient-map-universal-property.md) lets the sign-invariant formulas descend.
- [Compact subsets of Hausdorff spaces are closed](../../../../Topology/general-topology/hausdorff-separation/compact-in-hausdorff-closed.md), so the continuous bijection from the glued hemisphere quotient to $K$ is a homeomorphism.

## Sources

- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=286), ENS 2006–07, E.164, parts I and IV, pp. 285–287; solution pp. 300–301 and 303–306. The degree-two calculation above corrects the real cohomology value printed on p. 306.
- Donald M. Davis, [*Projective product spaces*](https://arxiv.org/abs/0908.0525v2), §1, (1.1), p. 1, gives the unmarked quotient as a sphere bundle for positive-dimensional sphere factors. Theorem 2.8, p. 4, identifies the invariant cohomology classes over the rationals and over fields of odd prime order. It is the choice of $t$ here that marks the equator and determines its normal line.
