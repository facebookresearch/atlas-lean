# Thickening a figure eight and lifting its two lobes

A positive circuit of the left lobe advances the root label by one modulo $n$ (so it fixes the only root when $n=1$); a circuit of the right lobe fixes the label for every $n$. The same distinction explains why a surface built from the curve is connected, although cutting it open in the right places leaves $2n$ cylinders.

In the complex plane write $w=x+iy$. Fix an integer $n\ge1$ and $0<\varepsilon<1$. Use the real polynomial

$$
f(w)=y^2+(x-1)^4-2(x-1)^2.
$$

Consider two different sets: the plane curve $C_n=\{z:f(z^n)=0\}$ and the surface $S_n=\{(z,t): f(z^n)^2+t^2=\varepsilon^2\}$ in $\mathbb C\times\mathbb R$. The first is the image of one immersed circle with $n$ crossings. The second is a closed connected smooth orientable surface of genus $n+1$. The origin does not lie on the curve, and the surface misses the entire axis $z=0$, because $f(0)=-1$.

**Read the level curves downstairs.** Put $s=x-1$. The equation $f=c$ is $y^2=1+c-(s^2-1)^2$. Allowed values of $s$ therefore satisfy $|s^2-1|\le\sqrt{1+c}$ when $c\ge-1$. For $-1<c<0$ this gives two disjoint closed intervals, for $c>0$ one. The two square-root graphs meet at each interval's endpoints, making one oval per interval. They are smooth there: $\nabla f=(4x(x-1)(x-2),2y)$ vanishes only at the two minima $w=0,2$ of value $-1$ and the saddle $w=1$ of value zero. Below $-1$ the level is empty. At $-1$ it consists of the two minima. At zero the graphs cross at $1$ with distinct slopes: near $s=0$ they are $y=\pm s\sqrt{2-s^2}$. Four half-arcs meet there, so this is not an embedded curve at the crossing.

**Follow one root.** On the punctured plane, writing $w=r e^{i\theta}$ on a slit disc labels its roots by the angles $(\theta+2\pi j)/n$, $j$ modulo $n$. For a based loop whose argument increases by $2\pi k$, continuation sends $j$ to $j+k$. Thus one orbit of labels gives one connected lift of an oval. Of the two ovals at $-1<c<0$, the left one encloses zero (its two real intercepts straddle zero), while the right lies in $x>1$. Oriented positively, their winding numbers are one and zero. Upstairs this makes **one** circle covering the left oval $n$ times and **$n$** circles over the right. The single positive-level oval encloses zero and has just one lifted circle. At $c=-1$ there are $n+1$ isolated points upstairs, including $z=0$; the punctured-plane covering argument does not apply at zero.

At the singular level, parametrise the two lobes together by $w(\theta)=1+\sqrt2\sin\theta+i\sin(2\theta)$. Substitution gives $f=0$, and the two choices of the cosine for each sine give both square-root branches. The two derivative components never vanish together. This parametrisation visits $w=1$ twice. Based there at $\theta=0$, the full circuit crosses the negative real ray just once, at $\theta=3\pi/2$, going downwards. Its argument thus increases by $2\pi$. A continuously chosen root returns to its starting value after $n$ circuits, visiting every label. It is smooth with nonzero velocity because $z\mapsto z^n$ is a local diffeomorphism there. Its image is all of $C_n$, with a transverse double point at each $z^n=1$ and no other singularity. The restriction $C_n\to C_1$ is a covering of the **images with their subspace topologies**, even at their crossings (restrict the root charts); those images are not the parameter circles.

**Thicken, then double.** Project $S_1$ to the $w$-plane. Above the interior of $D=\{|f|\le\varepsilon\}$ there are two graphs $t=\pm\sqrt{\varepsilon^2-f^2}$, joined exactly over its boundary. The outer oval $f=\varepsilon$ bounds a disc; remove the interiors of the two discs bounded by $f=-\varepsilon$ to get $D$. Indeed on each allowed vertical line the sublevel $f\le c$ is the interval between the two square-root graphs. Thus $D$ is a disc with two holes, also called a pair of pants, and $S_1$ is its topological double. This proves connectedness. Smoothness at the joins is a separate test: the derivative of $f^2+t^2$ is $2f\,df+2t\,dt$. If $t=0$ then $f=\pm\varepsilon$ is a regular value; if $t\ne0$ the $dt$ coefficient suffices. The level is compact since $f=y^2+(s^2-1)^2-1$ tends to infinity at infinity. Its nonvanishing gradient orients it.

The map $(z,t)\mapsto(z^n,t)$ restricts to an unbranched smooth $n$-sheeted cover $S_n\to S_1$: take all $n$ root branches on the same neighbourhood and leave $t$ unchanged. This is a pullback along $(w,t)\mapsto w$, with its ordinary subspace topology. It is **not** connected just because it has $n$ sheets. On the outer oval $(w,0)$ one positive circuit acts by $j\mapsto j+1$. All points of a chosen fibre therefore lie in the same component, and lifting paths in the connected base reaches every other fibre. Multiplying $z$ by an $n$th root of unity gives its cyclic deck group: these $n$ transformations exhaust it because a deck map on a connected cover is determined by one point. The cover is compact (the defining level is closed and bounded) and orientable. Each pant has Euler characteristic $-1$, and its boundary circles contribute zero to the double. Lifting a finite triangulation multiplies every cell count by $n$, so $2-2g(S_n)=n\chi(S_1)=-2n$.

**Cut the surface into circle families.** In the $w$-plane delete the segments $I=\{1\}\times[-2,2]$ and $J=[0,2]\times\{0\}$, taking out everything above them. On $S_1$, $x=1$ implies $|y|\le\sqrt\varepsilon$, so the first cut separates the choices $x<1$ and $x>1$. On either side let $u=(x-1)^2-1$; the inverse is $x=1\pm\sqrt{1+u}$. In these coordinates $u>-1$, $f=u^2+y^2-1$, and the second cut removes the nonpositive real axis of the $u+iy$ plane wherever it is in the chart. Use angles

$$
(f,t)=\varepsilon(\cos\alpha,\sin\alpha),\qquad u+iy=R e^{i\theta},\qquad R=\sqrt{1+\varepsilon\cos\alpha},\quad -\pi<\theta<\pi.
$$

Here $\alpha$ is a circle coordinate, not a chosen global argument. For fixed $\alpha$ the allowed angles form an open interval about zero. To see that these varying intervals really give a smooth product, put $b=\tan(\theta/2)$. The condition $u>-1$ becomes $A(b)=1+R+(1-R)b^2>0$. Use the real coordinate $h=\int_0^b(1+A(v)^{-2})\,dv$. For each $\alpha$ it increases from $-\infty$ to $+\infty$: at a finite endpoint $A$ has a simple zero, and at an infinite endpoint the integrand is at least one. Both $h$ and its inverse are smooth in the parameter, by differentiation and the inverse function theorem. Consequently $(e^{i\alpha},h)$ gives an open cylinder, **fibred by circles over $h$**, on each side. The left piece avoids the nonnegative real ray in the original $w$-plane; the right lies in $x>1$. A logarithm on each slit domain gives $n$ separate root sheets there. Exactly $2n$ open cylinders remain upstairs.

**Put a saddle field on the uncut surface.** Downstairs take the ambient field $Y=(f_y,-f_x,0)$. It preserves both $f$ and $t$, hence is tangent to $S_1$, including at the joins. The only zeros are $(1,\varepsilon)$ and $(1,-\varepsilon)$ in complex-point and height notation. Near either zero, $t$ can be solved for smoothly; $p=s\sqrt{2-s^2}$ and $q=y$ are local surface coordinates, since $p'(0)=\sqrt2$. Now $f=q^2-p^2$, so in these coordinates

$$
Y=2p'(s)\big(q\,\partial_p+p\,\partial_q\big).
$$

Multiply by a positive smooth function of $s$ equal to $1/(2p'(s))$ near zero and one outside a slightly larger interval where $p'>0$ (interpolate with a smooth cutoff). This gives the **exact** linear saddle, not only its linearisation. Pull the field up by the inverse derivative on each root sheet. These definitions agree on overlaps by uniqueness, and the local diffeomorphism copies the saddle chart at each of the $2n$ zeros. Cutting was useful to see the circles; the field itself is smooth on the whole closed surface.

## Depends on

- [Immersed branches and embedded images](../immersions/embedded-images-and-finite-coverings.md)

## Proof depends on

- [Regular level sets are locally graphs](regular-level-set-local-graph.md)
- [Gluing pants and counting Euler characteristic](../../../Topology/manifolds-geometric-topology/surfaces-from-pairs-of-pants/compact-pants-decompositions.md)

## Sources

- Frédéric Paulin, *Géométrie différentielle élémentaire*, ENS 2006–07, [E.41, pp. 43–44](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=43) and [indication, pp. 57–59](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=57): level curves, parametrisation, regularity and power covering. On p. 59 the outer oval belongs at $t=0$, not $t=\varepsilon$. The winding argument justifies connectedness of the lift; the genus is a consequence, not a requested answer in E.41.
- Paulin, [E.76, p. 87](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=87), specifies the two cuts and asks for the circle fibration and component count. [E.82, p. 116](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=116), asks for the field with the displayed saddle at its zeros. Neither has a numbered solution in the indications; the product coordinate and rescaled field above give independent constructions.
- Tau Ceti Project, [*Universal covers*, Stage 2, item 8](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/Completed/UniversalCovers/README.md#L111-L124), for the description of connected covers by transitive actions on a fibre and the deck group of a regular cover. The winding of the quartic lobes is computed here.
