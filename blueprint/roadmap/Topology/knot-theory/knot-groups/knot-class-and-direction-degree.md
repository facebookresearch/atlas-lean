# The linking number as a meridian coordinate

Let $a,b:S^1\hookrightarrow\mathbb R^3$ be disjoint oriented smooth knots and let $U=\mathbb R^3\setminus a(S^1)$. Take a small transverse disk that meets $a$ just once, in its interior. Orient it so that the positive tangent to $a$ followed by a positive basis of the disk orients space. The oriented boundary $\mu$ of this disk is a **positive meridian**.

The class $[\mu]$ generates $H_1(U;\mathbb Z)$. The coordinate of $[b]=b_*[S^1]$ in this generator is the degree of the map that looks from the first component towards the second:

$$
[b]=\deg(G)[\mu],\qquad G(s,t)=\frac{b(t)-a(s)}{\lVert b(t)-a(s)\rVert}.
$$

Orient the parameter torus by $s$ first, $t$ second, and the sphere by its outward normal first. Degree here is the multiplier on integrals of top forms. The formula identifies a homology class in a marked complement with a signed count of directions; the abstract group $\mathbb Z$ by itself does not choose the sign.

## Expansion

- **Obtain a coordinate on loops.** The complement of the embedded circle in $S^3$ has first integral homology $\mathbb Z$. Removing infinity does not change this group: excision in a three-ball gives zero relative homology in degrees one and two. Fix a base point in $U$. Any based loop has a smooth representative stationary near its ends; a sufficiently close smoothing and the straight-line homotopy to it stay in the open complement. Homotopic loops give homotopic direction maps. Concatenating based loops adds their degrees, as one sees by splitting the integral over the second parameter. The integer therefore factors through the abelianization of the knot group, which is $H_1(U;\mathbb Z)$. Changing the base path conjugates a loop and leaves this coordinate unchanged.
- **Fix the sign on a meridian.** With the disk $D$ oriented as above, $(s,x)\mapsto x-a(s)$ on $S^1\times D$ has one transverse zero. Its derivative there has columns $(-a',D_1,D_2)$ and therefore sign $-1$. On a small outward sphere around the zero the normalized map has degree $-1$, by comparison with its linear part. Excise that ball and apply Stokes to the pullback of the sphere area form: the degree on the outer boundary with its induced orientation is also $-1$. But that boundary is $-S^1\times\partial D$. In the parameter order of $G$, the meridian therefore gives $+1$. A homomorphism from an infinite cyclic group taking $[\mu]$ to $1$ is an isomorphism, so $[\mu]$ is a generator and the displayed formula follows.
- **Track changes of orientation and changes of the curves.** A simultaneous continuous deformation with the two images disjoint at each time gives a homotopy of direction maps. Between smooth endpoints the degree is unchanged, even if a component ceases to be embedded during the deformation. Reversing one component negates the degree. Interchanging the two components preserves it: the swap on the torus and the antipodal map on the sphere each reverse orientation.
- **Count crossings of the two components.** Take a regular projection towards a viewer in the direction $u$. Orient the screen so that a positive screen basis followed by $u$ orients space. At a mixed crossing use the sign of the projected tangents in the order **(over, under)**. Where $b$ passes over $a$, the direction is $u$ and the local degree sign is $-\operatorname{sgn}\det(u,a',b')$. Where $a$ passes over $b$, the direction is $-u$ and the sign is $+\operatorname{sgn}\det(u,a',b')$. These are exactly the two over-then-under signs. Either pole’s signed regular-fibre sum gives the degree, so the coefficient is also half the signed sum over all mixed crossings. Self-crossings are not counted.
- **Compute the Gauss integral.** The sphere form $\Omega_u(v,w)=\det(u,v,w)/(4\pi)$ has total integral one. Pulling it back by $G$ gives the coefficient as the double integral of $\det(a(s)-b(t),a'(s),b'(t))/(4\pi\lVert a(s)-b(t)\rVert^3)$ against $ds\,dt$, over one positively oriented period of each curve. The minus sign from differentiating in $s$ accounts for the numerator $a-b$ although the direction map uses $b-a$. Unit-speed parametrizations are not required.
- **Compute the same integer on a spanning surface.** Suppose $a$ is the oriented boundary of a compact oriented smooth surface $\Sigma$ in space, and $b$ is transverse to its interior. Apply the boundary argument to $(x,t)\mapsto b(t)-x$ on $\Sigma\times S^1$. Each intersection contributes the sign of an oriented tangent basis of $\Sigma$ followed by $b'$. A filling disjoint from $b$ gives zero, but zero linking number alone does not imply that a link is split. For a nonzero sign check, take $a(s)=(\cos s,\sin s,0)$ and $b(t)=(1+\tfrac12\cos t,0,\tfrac12\sin t)$. The positive disk bounded by $a$ meets $b$ only at $t=\pi$, where $b'$ points downwards. This ordered, oriented pair has coefficient $-1$.

## Depends on

- [Two-component link](../knots-links-and-ambient-isotopy/two-link.md)
- [Complement of a knot](knot-complement.md)
- [Integral singular homology](../../algebraic-topology/hurewicz-theorem/integral-homology.md)
- [Fundamental class of a closed oriented manifold](../../algebraic-topology/fundamental-class.md)
- [The multiplier of the top-form integral](../../../Geometry/differential-topology/mapping-degree-by-integration/top-degree-pullback-and-integration.md)
- [Knot group](knot-group.md)
- [Regular projections](../knot-diagrams/is-regular-projection.md)
- [Over-strand preimage of a crossing](../knot-diagrams/over-point.md)
- [Under-strand preimage of a crossing](../knot-diagrams/under-point.md)
- [Projected tangent vector](../knot-diagrams/tangent.md)

## Proof depends on

- [First homology is the abelianized fundamental group](../../algebraic-topology/hurewicz-theorem/hurewicz-h1-abelianization.md)
- [Measuring degree on a regular fibre](../../../Geometry/differential-topology/mapping-degree-by-integration/signed-fibres-over-regular-values.md)
- [Outward-first orientation of the boundary](../../../Geometry/differential-topology/stokes-theorem-on-manifolds-with-boundary/outward-first-boundary-orientation.md)
- [Stokes’ theorem for a smooth manifold with boundary](../../../Geometry/differential-topology/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)

## Sources

- [Meilhan, *Linking number and Milnor invariants*, §2, Theorems 2.1–2.3, pp. 1–2](https://arxiv.org/pdf/1812.03319v1#page=1): the meridian coefficient, oriented surface intersections and crossing counts.
- [Shonkwiler and Vela-Vick, *Higher-dimensional linking integrals*](https://doi.org/10.1090/S0002-9939-2010-10603-2), [§2, Lemma 2.1 and Theorem 2.2, author copy pp. 3–4](https://www.math.colostate.edu/~clayton/research/papers/HigherDimLink.pdf#page=3). Their first-minus-second map differs from $G$ by the antipode; in dimension three this reverses the degree. Their integral formula permits general oriented local parameters.
- [Hatcher, *Algebraic Topology*, Theorem 2A.1, pp. 166–167](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=175) and [Proposition 2B.1(b), pp. 169–170](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=178): abelianization and the homology of the complement of a circle in the three-sphere. The local disk calculation fixes the meridian sign.
- [Paulin, *Géométrie différentielle élémentaire*, §6.6.3, pp. 276–279, Propositions 6.63–6.64](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=276): disjoint deformations, projections and the integral. With the orientations used here, the pole signs are determined by over-then-under tangents, not by the local-index sign printed on p. 278. [Sadun, *Notes on Differential Forms*, ch. 6 §4](https://arxiv.org/pdf/1604.07862v1#page=56) gives the signed-fibre theorem; Exercise 12 poses the linking-integral calculation.
- [Geometric topology roadmap, §4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/GeometricTopology/README.md#L2347-L2369): curricular context for comparing the meridian, diagram and surface descriptions.
