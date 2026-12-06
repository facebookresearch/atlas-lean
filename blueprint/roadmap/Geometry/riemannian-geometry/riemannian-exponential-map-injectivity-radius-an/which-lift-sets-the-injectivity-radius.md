# Which lift sets the injectivity radius?

Let $\pi:E\to M$ be a surjective smooth covering and a local Riemannian isometry between connected, nonempty, finite-dimensional smooth Riemannian manifolds without boundary. Use positive metrics and intrinsic distances. For $x$ above $p$, let $\delta(x)$ be the infimum of the distances from $x$ to the **other** points above $p$; an empty infimum is $+\infty$. A fibre can be larger than the orbit of any one of its points under the deck group.

## Distance and the two radius bounds

Projection preserves the length of every piecewise smooth path, so each possible endpoint upstairs gives an upper bound for the distance downstairs. Conversely, lift a path of length within $\varepsilon$ of $d_M(p,q)$ from $x$. Its length does not change and its endpoint belongs to the target fibre. Let $\varepsilon$ decrease to zero. If $M$ is complete, lift a distance-realising geodesic instead: the lower bound for each upstairs distance then forces equality for that endpoint.

For the radius comparison assume completeness; for a connected Riemannian cover completeness of either metric implies completeness of the other. Put $A=d\pi_x$. A local isometry transports the metric-compatible torsion-free connection to the connection of the same kind on the image sheet. Geodesic initial-value uniqueness then gives $\pi\exp_x(v)=\exp_p(Av)$; completeness makes both sides available for every $v$. Differentiating at $v$, with tangent spaces of vector spaces identified by translation, gives

$$
d\pi_{\exp_x(v)}\circ d(\exp_x)_v=d(\exp_p)_{Av}\circ A.
$$

Both outside identifications are linear isometries, so a singular differential upstairs and one downstairs occur at corresponding vectors. On the open ball of any radius admissible downstairs, equality of images upstairs would give equality downstairs and hence equality of vectors. This bounds the downstairs radius by the upstairs one.

Now take another $x'$ above $p$ and a unit-speed minimiser from $x$ to $x'$ of length $L$. Project it and traverse its two halves from their respective ends to the midpoint. These are geodesics starting at $p$. If they had the same initial velocity they would agree up to and including the midpoint by uniqueness. Their velocities there would have to agree too, but they are opposite and of unit norm. Thus two different tangent vectors of length $L/2$ have the same image under $\exp_p$. Every open ball of radius **greater** than $L/2$ fails the injectivity test. Taking the infimum over the other fibre points proves the second upper bound.

For the reverse bound take a positive $r$ strictly below both proposed bounds. Two distinct tangent vectors of norm less than $r$ with the same downstairs image would lift, via $A^{-1}$, to radial paths from $x$ ending at different points by upstairs injectivity. After the first lift, continue by lifting the **reverse** of the second downstairs path. This ends above $p$, but cannot end at $x$: reversing this last lift would give another lift of the second path from $x$, with a different endpoint. The concatenation would reach another sheet above $p$ in length less than $2r$, contradicting $2r<\delta(x)$. Together with nonsingularity, injectivity makes $r$ admissible. Taking suprema proves the minimum formula, also when the bound is infinite.

## Which loop, and on which sheet?

A loop based at $p$ with nonclosed lift from $x$ has length at least $\delta(x)$. Conversely project paths from $x$ approaching the distance to other points of its fibre. This identifies the two infima, including $+\infty$ on a one-sheet cover. In the complete case a nonempty set of competitors has a nearest point: the fibre is closed and discrete, and a closed ball through one competitor is compact. Projecting a shortest segment to a nearest competitor attains the based length. The projected loop is geodesic in its interior; its velocities at the **basepoint** need not match.

The based loop test depends on $x$: it excludes the stabiliser of that sheet under monodromy, not every nonidentity loop class. In contrast, taking the infimum over *all* $x$ in the pointwise formula gives

$$
\operatorname{inj}(M)=\min\left\{\operatorname{inj}(E),\tfrac12\inf_{x\in E}\delta(x)\right\}.
$$

Here it suffices that a loop move one sheet. This property survives a change of basepoint or free homotopy, since the induced permutations of the fibres are conjugate by transport. For a nontrivial cover of a **closed** base, de Smit–Gornet–Sutton compare lengths in free homotopy classes: a shortest closed geodesic having some nonclosed lift exists, and every shorter loop closes on every sheet. This identifies its length with the all-centres infimum in the formula. Their covering radius, the supremum of radii for which the cover is trivial over **every** open metric ball, is precisely half this length. Neither that global attainment nor a positive global lower bound is needed for the complete, noncompact comparison.

For a regular cover the deck group acts transitively on each fibre. This simplifies both fibre infima but does not remove the upstairs radius from the minimum. For example, cover the product of the unit round sphere $S^2$ and the circle of circumference $4\pi$ by the product with the circle of circumference $8\pi$. The distance to the other sheet is $4\pi$; the upstairs radius is $\pi$, strictly smaller than $2\pi$. Indeed the product exponential splits: it is injective and nonsingular below both factor radii, and a failure in one factor already gives a failure in the product. Simple connectivity alone likewise says nothing about the exponential being globally injective, as the sphere shows.

## A finite-volume quotient with no common sheet radius

Give $G=\mathrm{SL}_2(\mathbb R)$ a left-invariant Riemannian metric. Left multiplication by $\Gamma=\mathrm{SL}_2(\mathbb Z)$ is free on $G$, even though $\Gamma$ has torsion. The quotient map $p:G\to X=\Gamma\backslash G$ is a Riemannian covering. Its base has finite volume: the volume on $G$ is left Haar measure and $\Gamma$ is a lattice.

At $g$, the distance to the other points of its fibre is $\delta(g)=\inf_{\gamma\ne1}d(1,g^{-1}\gamma g)>0$: the nonidentity elements of the **conjugate** subgroup stay away from $1$. If $2r<\delta(g)$, the translates of $B(g,r)$ are disjoint and each projects homeomorphically onto $B(p(g),r)$. Separation of $\Gamma$ at $1$ alone does not make this choice of $r$ uniform in $g$.

Indeed, take $u=\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$ and $a_y=\operatorname{diag}(\sqrt y,1/\sqrt y)$ for $y>0$. Left invariance gives

$$
d(a_y,ua_y)=d(1,a_y^{-1}ua_y)=d\!\left(1,\begin{pmatrix}1&1/y\\0&1\end{pmatrix}\right)\longrightarrow 0 \qquad (y\to\infty).
$$

Thus for every fixed $r>0$, the ball $B(a_y,r)$ eventually contains two distinct lifts of one point, $a_y$ and $ua_y$. The upstairs injectivity radius is a positive constant by left invariance. The covering formula gives $\operatorname{inj}_X(p(g))=\min\{\operatorname{inj}_G(1),\delta(g)/2\}$: the pointwise radii are positive but tend to zero along these centres. There is no need for $ua_y$ to be a nearest lift.

## A fibre that is not a deck orbit

Write the base group elements as $(a,b)$ with $a,b\in\mathbb Z$, acting by $(u,v)\mapsto((-1)^b u+2a,v+b)$. This free, properly discontinuous action pairs the sides of a rectangle to give the flat Klein bottle. The subgroup $H$ of elements $(3m+k,2k)$ acts by lattice translations; its quotient of the plane is the covering torus. The six classes of the form $H(a,b)$ are distinguished by $j=b\bmod 2$ and $i=(a-\lfloor b/2\rfloor)\bmod 3$. Even-height elements commute with $H$, but an odd one conjugates $(1,2)$ to $(-1,2)\notin H$. Hence the normaliser modulo $H$, the deck group, has order three. Right multiplication by $(1,2)$ changes $i$ by $(-1)^j-1$ and preserves $j$: this one based loop closes on three sheets and not on the other three.

Distances from the origin in either flat quotient are minima of Euclidean lengths over representatives: lift paths to the plane for one inequality and use straight segments for the other. A nonzero lattice vector $(6m+2k,2k)$ has length at least $6$ for $k=0$, at least $\sqrt{8}$ for $|k|=1$, and at least $4$ for $|k|\geq2$. The vector $(2,2)$ attains $\sqrt{8}$. For the other sheets over the origin, minimise instead over $(2a,b)$ outside the lattice. The least length is $1$, realised at $(0,1)$; restricting to deck translates forces even $b$ and gives $2$ instead. In a free Euclidean quotient the pointwise radius is half the nearest nonidentity displacement: a collision of vectors of norms less than $r$ forces a displacement less than $2r$ by the triangle inequality, and a nearest displacement gives two lifts of its midpoint at half that length. The upstairs and downstairs radii are therefore $\sqrt{2}$ and $1/2$; the deck-only substitution would give $1$ downstairs.

The ordinary distance test also distinguishes the two sets. Use the lift represented by $(0,5/4)$ as target. Over the whole fibre the vectors to minimise have coordinates $(2a,b+5/4)$, giving $1/4$ at $b=-1$, $a=0$. In the chosen target's deck orbit $b$ must be even, giving $3/4$ at $b=-2$, $a=0$. Specifying the single target lift forces $(a,b)\in H$ and gives $5/4$: at $b=-2$ the horizontal coordinate has magnitude at least $2$, and no other nonzero even height improves on $5/4$.

## Expansion

- For every $q\in M$, identify $d_M(p,q)$ with the distance from $x$ to the whole fibre over $q$. This needs no completeness; if the base is complete the infimum is attained.
- For complete metrics, compute the pointwise radius of the genuine exponential as $\operatorname{inj}_M(p)=\min\{\operatorname{inj}_E(x),\delta(x)/2\}$.
- Identify $\delta(x)$ with the infimum of lengths of loops at $p$ that do not close when lifted from $x$. For complete metrics take the infimum over all $x$ to get the global radius comparison; for a nontrivial cover of a closed base, half this all-sheets infimum is the covering radius, half the shortest length of a closed geodesic with some nonclosed lift.
- Compute the six-sheet flat torus cover of the Klein bottle with base glide $(u,v)\mapsto(-u,v+1)$, horizontal period $2$ and upstairs lattice generated by $(6,0),(2,2)$. At the origin the nearest other sheet is at distance $1$, the nearest nonidentity deck translate at distance $2$, and the upstairs and downstairs radii are $\sqrt{2}$ and $1/2$.

## Depends on

- [Geodesic exponential](is-riemannian-exp.md)
- [Pointwise radius](injectivity-radius-at.md)
- [Global radius](injectivity-radius.md)
- [Closed geodesics, with matching velocities at the join](../../metric-geometry/geodesics-in-metric-spaces/is-closed-geodesic.md)

## Proof depends on

- [Distance-realising segments](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md)
- [Metric and geodesic completeness](../hopf-rinow-theorem/hopf-rinow.md)
- [Uniqueness of the Levi-Civita connection](../levi-civita-connection/levi-civita-exists-unique.md)

## Sources

- V. Kapovitch and A. Lytchak, [*Structure of submetries*](https://www.math.toronto.edu/vtk/submetry-arxiv.pdf), §2.2, Lemma 2.1, p. 8 (distance to a fibre).
- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*, I](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), 9 October 2025, §§18.1–2, pp. 532–537 (exponentials under local isometries and geodesic lifts).
- B. de Smit, R. Gornet and C. J. Sutton, [*Sunada’s method and the covering spectrum*](https://arxiv.org/pdf/0905.0380v2), Def. 3.1 and Cor. 4.5, pp. 8 and 13 (the global covering radius, not the pointwise exponential formula).
- F. Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf), 2026–27, Prop. 3.29, pp. 285–286, for completeness. S. Xu, [*Local estimate on convexity radius and decay of injectivity radius in a Riemannian manifold*](https://arxiv.org/pdf/1704.03269v2), pp. 2, 5, eq. (1.9), gives the pointwise minimum in terms of conjugacy and geodesic loops, not a covering formula. In that comparison closing loops from the chosen sheet lift to loops upstairs; the least nonclosing length is the other-fibre distance computed here.
- A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §1.3, Prop. 1.39, printed p. 71 (PDF p. 80), for the normaliser description of the deck group. The six-sheet distances above are computed from the two actions.
- [Path lifting and uniqueness](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/Lifting.lean#L217-L279) and [exponential naturality under a local Riemannian isometry](https://github.com/TauCetiProject/TauCeti/blob/57da32e3513e1f8eb468a9f7c25c13c3e8079d77/TauCeti/Geometry/Manifold/Riemannian/Isometry/Exponential.lean#L126-L180), for these proof inputs.
- [Tau Ceti Riemannian geometry roadmap, R4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/RiemannianGeometry/README.md#L2544-L2564) and [R4.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/RiemannianGeometry/README.md#L2588-L2600), for the covering and radius settings.
- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §8.1, p. 72, Lemma 8.2 (the centre-independent radius corrected in the example above), and p. 73, Example (1) (finite covolume of the modular lattice, stated there); §8.3, p. 75, Lemma 8.7, for the diagonal conjugation of a shear.
