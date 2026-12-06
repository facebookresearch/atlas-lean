# Thickening a figure eight and lifting its two lobes

A loop around one lobe of a figure eight need not act on its $n$th roots in the same way as a loop around the other. In this example the left lobe surrounds the origin; the right does not. This distinction determines which lifted curves are connected. It also gives a way to recognise the surface obtained by thickening the figure eight before taking roots.

Write $w=x+iy$, fix an integer $n\ge1$ and a real number $0<\varepsilon<1$, and put

$$
f(w)=y^2+(x-1)^4-2(x-1)^2.
$$

The plane curve $C_n=\{z:f(z^n)=0\}$ is the image of one immersed circle with $n$ transverse crossings. The surface

$$
S_n=\{(z,t)\in\mathbb C\times\mathbb R:f(z^n)^2+t^2=\varepsilon^2\}
$$

is smooth, closed, connected and orientable, of genus $n+1$. It covers $S_1$ cyclically with degree $n$. We will see how two cuts downstairs separate its preimage into $2n$ open cylinders, and why there exists a smooth vector field on the **uncut** surface with exactly $2n$ zeros, all ordinary saddles.

**Read the ovals downstairs.** With $s=x-1$, the level $f=c$ has equation $y^2=1+c-(s^2-1)^2$. The gradient $(4x(x-1)(x-2),2y)$ vanishes just at the two minima $w=0,2$ of value $-1$ and at $w=1$ of value zero. Below $-1$ the level is empty. For $-1<c<0$, the allowable $s$ form two disjoint closed intervals; for $c>0$, one. On each interval the upper and lower square-root graphs join at both ends to form a simple oval. At an endpoint the gradient is nonzero, so the local level graph is regular even where $y$ ceases to be a good function of $x$.

To label roots, continue an argument $\theta$ of $w$ along a path avoiding zero. The arguments of its roots are $(\theta+2\pi j)/n$, with $j$ modulo $n$. A loop of winding $k$ sends $j$ to $j+k$; the orbits of this permutation give the components above an oval. For $-1<c<0$, write $d=\sqrt{1+c}$. The left oval's real intercepts are $1-\sqrt{1+d}<0<1-\sqrt{1-d}$. Its positive circuit crosses the negative real ray once, downwards, and so advances the label by one. The right oval stays in $x>1$ and fixes every label. Thus there is **one** circle of degree $n$ over the left oval and **$n$** circles of degree one over the right. For $c>0$ the single oval also encloses zero and has just one lifted circle. For $n=1$, adding one modulo one fixes the only label and is still transitive. At $c=-1$ the preimage consists of zero and the $n$ roots of 2; no punctured-plane covering argument applies at zero.

**Lift the crossing without confusing the image with the parameter.** At level zero the branches near $w=1$ are $y=\pm s\sqrt{2-s^2}$ with distinct tangent lines. Four half-arcs meet, so the image is not an embedded curve there. Paulin parametrises the whole image by

$$
w(\theta)=1+\sqrt2\sin\theta+i\sin(2\theta).
$$

The two choices of cosine for a given sine give both branches; the derivative components never vanish together. Only $w=1$ is visited twice in one period. Starting there at $\theta=0$, the full circuit crosses the negative real ray just once, downwards at $\theta=3\pi/2$. A root followed continuously around it therefore closes after $n$ full circuits and visits every sheet. It is an immersion since taking a local root is a diffeomorphism. The crossings lift to the $n$ roots of 1 and there are no others. Restricting the root charts also gives a covering $C_n\to C_1$ of the **image subspaces**, including at the crossings; this is different from a covering between their parameter circles.

**Find the genus of the thickening.** Over the interior of the planar band $D=\{|f|\le\varepsilon\}$ there are two heights $t=\pm\sqrt{\varepsilon^2-f^2}$ in $S_1$. They agree precisely on its boundary. The region $f\le\varepsilon$ is the closed disc inside the outer oval: its vertical sections fill the intervals between the two graphs. For $f<-\varepsilon$ the same description gives the interiors of two disjoint inner discs. Thus $D$ is a disc with two holes, a pair of pants. The two height graphs exhibit $S_1$ as its topological double, in particular connected. To check smoothness at the joins, differentiate $f^2+t^2$. For $t\ne0$ the $dt$ coefficient suffices, and at $t=0$ the value $f=\pm\varepsilon$ is nonzero and regular. This is a regular real-analytic level surface. It is compact since $f=y^2+(s^2-1)^2-1$ tends to infinity at infinity. Its nonvanishing normal gradient orients it.

The surface misses the axis $w=0$, since $f(0)=-1$. The $n$ local root branches with $t$ left unchanged therefore exhibit $(z,t)\mapsto(z^n,t)$ as a smooth covering $S_n\to S_1$, the pullback of the punctured-plane cover by $(w,t)\mapsto w$. On the outer rim, where $f=\varepsilon$ and **$t=0$**, one positive circuit cycles all $n$ sheets. Hence all points in that fibre lie in one component; lifting paths in $S_1$ reaches every other fibre. This proves connectedness, which does not follow from the sheet count alone. Multiplication by the $n$th roots of unity gives all deck transformations: on a connected cover a deck map is determined by the image of one point. The cover is oriented by pullback and is closed and bounded in $\mathbb C\times\mathbb R$. Each pant contributes $-1$ to the Euler characteristic of the double, and its cuffs contribute zero. Each cell of a finite cellulation lifts $n$ times. Thus $2-2g(S_n)=n\chi(S_1)=-2n$.

**Cut the surface into cylinders.** In the $w$-plane delete the segments $I=\{1\}\times[-2,2]$ and $J=[0,2]\times\{0\}$, taking out everything above them. On the band, $x=1$ implies $|y|\le\sqrt\varepsilon$, so $I$ removes the entire slice separating $x<1$ from $x>1$. On either side set $u=(x-1)^2-1$. Then $u>-1$, $f=u^2+y^2-1$, and $x=1-\sqrt{1+u}$ on the left, $x=1+\sqrt{1+u}$ on the right. In either chart $J$ removes the part with $y=0$ and $-1<u\le0$. Consequently there are coordinates

$$
(f,t)=\varepsilon(\cos\alpha,\sin\alpha),\qquad
u+iy=R e^{i\theta},\qquad R=\sqrt{1+\varepsilon\cos\alpha}>0,
$$

with $e^{i\alpha}$ a circle parameter and $-\pi<\theta<\pi$ a single-valued angle. The remaining inequality is $R\cos\theta>-1$. Equivalently, $|\theta|<m(\alpha)$, where $m=\pi$ if $R\le1$ and $m=\arccos(-1/R)$ if $R>1$. The width $m$ is positive and **continuous**, including at $R=1$. Division by $m$ sends each interval onto $(-1,1)$, with inverse multiplication by $m$. This gives a homeomorphism of each piece with $S^1\times(-1,1)$; it is not asserted to be a diffeomorphism. Both are real-analytic surfaces without boundary: the piece is open in a regular analytic level, and the cylinder has its product atlas. The uniqueness of analytic surface type up to diffeomorphism (Paulin, Theorem 2.13) now gives the existence of a diffeomorphism.

To lift these two cylinders use the **original** $w$-plane. On the left, $x<1$ and the part of the nonnegative real ray there has been removed by $J$. On the right, $x>1$ already admits a single choice of argument. Each side therefore has $n$ distinct smooth root branches. Upstairs one obtains $2n$ disjoint open cylinders. Projecting each cylinder to its interval gives a smooth circle fibration over a disjoint union of $2n$ intervals.

**Build a field with only saddles.** On a different genus-two model, Zorich exhibits a surface made from two slit tori carrying a holomorphic one-form $\omega$ with precisely two simple zeros (Figure 33). These slits are not the two cuts above. At either simple zero there is a complex coordinate $v=p+iq$ in which $\omega=v\,dv$. Thus

$$
\operatorname{Im}\omega=q\,dp+p\,dq.
$$

Choose disjoint coordinate discs about the zeros. Take a smooth background Riemannian metric on the model. Using smooth cutoffs supported in the discs and equal to one on smaller discs, interpolate there between the background and $dp^2+dq^2$. Convex combinations of positive definite metrics remain positive definite. Take the vector field metrically dual to $\operatorname{Im}\omega$ for the resulting smooth metric. In each smaller disc it is **exactly** $q\,\partial_p+p\,\partial_q$. Elsewhere it has no further zeros: a nonzero complex-linear one-form on a complex line has image all of $\mathbb C$, hence its imaginary part is not the zero real covector.

The model and $S_1$ are closed connected orientable genus-two surfaces, so the surface classification makes them homeomorphic. Both are real analytic, hence some diffeomorphism transports this field to $S_1$. Pull the field back to $S_n$ by the inverse of the covering differential on each sheet. The two zeros each have $n$ preimages and each saddle chart lifts unchanged. This proves existence, without prescribing a metric, a diffeomorphism or the positions of the saddles.

## Depends on

- [Immersed branches and embedded images](../immersions/embedded-images-and-finite-coverings.md)

## Proof depends on

- [Regular level sets are locally graphs](regular-level-set-local-graph.md)
- [Regular level sets are manifolds](is-manifold.md)
- [Gluing pants and counting Euler characteristic](../../../Topology/manifolds-geometric-topology/surfaces-from-pairs-of-pants/compact-pants-decompositions.md)
- [Classification of compact surfaces](../../../Topology/manifolds-geometric-topology/classification-of-surfaces/classification-of-surfaces.md)
- [Existence of Riemannian metrics](../../riemannian-geometry/spaces-of-riemannian-metrics/riemannian-metric-existence.md)
- [Existence of smooth partitions of unity](../partition-of-unity-existence.md)

## Sources

- Frédéric Paulin, *Géométrie différentielle élémentaire*, ENS, 2006–07: [E.41, pp. 43–44](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=43) and [indication, pp. 57–59](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=57), for the levels, parametrisation, regularity and restriction of the power cover. The indication on p. 59 prints $t=\varepsilon$ for the outer rim; the defining equation gives $t=0$. The winding computation explains why the lifted surface is connected.
- Paulin, [E.76, p. 87](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=87) and [E.82, p. 116](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=116), pose the cut-surface and saddle-field questions; they do not give the two constructions used here. See [Thms. 2.13–2.14, pp. 22–23](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=22) for uniqueness of analytic surface type and compact surface classification, and [Porisme 2.22, p. 27](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=27) for regular fibres. The smoothing theorem supplies existence, not regularity of the interval-width formula.
- Paulin, [*Topologie algébrique élémentaire*, Cor. 6.13 and examples (1), (2), (4), p. 159](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=159), for finite cell counts and the Euler characteristic of a closed orientable surface. The double and the covering degree give the genus in this example.
- Anton Zorich, [*Flat Surfaces*, §3.3 and Fig. 33](https://webusers.imj-prg.fr/~anton.zorich/Papers/zorich_leshouches.pdf), in *Frontiers in Number Theory, Physics, and Geometry I*, Springer, 2006, pp. 439–586. Section 3.3 gives the local form of the differential at a zero; the surface in Fig. 33 (pp. 84–85 in the author's PDF) belongs to the stratum with two simple zeros. For the passage to a smooth field on the cover see Paulin, *Géométrie différentielle élémentaire*, [partitions of unity, p. 18](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=18), [smooth metrics, p. 265](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=265), and [pullback of vector fields by local diffeomorphisms, pp. 95–96](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=95).
- Tau Ceti Project, [*Universal covers*, Stage 2, item 8](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/Completed/UniversalCovers/README.md#L111-L124), for connected covers as transitive actions on a fibre and the deck group of a regular cover, not for the quartic computations.
