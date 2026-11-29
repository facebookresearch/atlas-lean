# How monotone bending separates circles of contact

Two tangent circles can bound nested discs and still share a point. A plane arc whose positive signed curvature decreases strictly gives a stronger comparison: the growing radius outpaces the displacement of the centre. The resulting gap keeps successive contact points apart even if the curve turns through several revolutions. On a sphere the analogous comparison uses the *pole* and angular radius of each circle. In unrestricted three-space there need not be any surface on which to compare discs, and monotone curvature alone does not prevent a return.

## Expansion

- On a smooth unit-speed interval with strictly decreasing $k>0$, set $r=1/k$ and let $C$ be the curvature centre. For $u<v$, the length of the centre path on $[u,v]$ equals $r(v)-r(u)$, even if $k'$ vanishes at individual parameters.
- The displacement satisfies $|C(v)-C(u)|<r(v)-r(u)$: wherever it moves, the centre follows the rotating normal, and cannot travel along a straight segment throughout $[u,v]$. Thus the **closed** osculating disc at $u$ is contained in the **open** disc at $v$. For positive strictly increasing curvature the inclusions run in the opposite order.
- For a compact such arc, the circles fill the closed annulus between the extreme circles, without pairwise intersections. A differentiable function on a neighbourhood of the annulus that is constant on each circle is constant throughout: its restriction to the original arc has zero derivative since that arc is tangent to its circle at every point.
- A smooth plane arc with strictly monotone signed curvature is injective. For curvature of one strict sign this follows from the disjoint circles. If the curvature changes sign, the osculating line at the unique zero separates the two families: each finite disc stays strictly on its own side, by nesting and passage to the limiting tangent half-plane.
- With positive strictly monotone curvature no line is tangent at two distinct parameters and no circle is tangent at three. A line tangent at two would touch two strictly nested discs without crossing either of their boundary circles. A third circle tangent to three nested boundaries cannot realise the required three tangencies. Allowing a change of curvature sign removes the line exclusion, even though simplicity survives.
- **On a round sphere.** After rescaling to unit radius, let $x(s)$ be the position on a smooth unit-speed arc, $T=x'$, $e=x\times T$, and $T'=-x+g e$. Its ordinary curvature is $q=\sqrt{1+g^2}$. The osculating circle is the spherical circle with pole $P=(gx+e)/q$ and angular radius $r=\operatorname{arccot}g\in(0,\pi)$: its plane has equation $\langle y,P\rangle=\cos r$ and is the osculating plane at $x$.
- With $N=T'/q$, $B=T\times N$ and torsion defined by $B'=-\tau N$, the pole is $B$, and $\tau=g'/(1+g^2)=-r'$. If space torsion is nowhere zero on the interval, $r$ is strictly monotone and the pole travels at speed $|r'|$. Its unit tangent is $\operatorname{sign}(g')(x-ge)/q$; its derivative has a nonzero $T$-component, whereas acceleration along a unit-speed great circle is radial. Thus the pole path is not a great-circle segment on any subinterval of positive length.
- For $s<t$ under this torsion hypothesis, spherical distance satisfies $d(P(s),P(t))<|r(t)-r(s)|$: the right side is the length travelled by the pole. By the triangle inequality the smaller closed spherical cap lies strictly inside the larger one. Each original position lies on its own cap boundary, so $x(s)\ne x(t)$. This is injectivity of the **position**, not of the unit tangent.
- **In unrestricted space.** A smooth regular arc in $\mathbb R^3$ can revisit a point with nonparallel velocities while its ordinary curvature strictly decreases. To construct one, prescribe a unit tangent $W(t)$ and take velocity $(1+\varepsilon t)|W'(t)|W(t)$ for small $\varepsilon>0$. Wherever $W'\ne0$ and $1+\varepsilon t>0$, curvature is $1/(1+\varepsilon t)$; a return from $0$ to $2\pi$ requires the integral of this velocity to vanish.
- Such a tangent can be obtained by a small perturbation. Take $U(t)$ on the unit sphere with longitude $t$ and latitude $\delta\sin(3t)$, $0<\delta<\pi/4$, and normalise $U(t)+a+\varepsilon t v$ to get $W(t)$, with $a\in\mathbb R^3$ and a fixed unit $v\perp U(0)$. At $a=0$, $\varepsilon=0$ the displacement vanishes by antipodal symmetry. Its derivative in $a$ there is $\int_0^{2\pi}(I-2UU^{\mathsf T})|U'|\,dt$, with positive eigenvalues: the arclength-weighted mean of $UU^{\mathsf T}$ is diagonal by the threefold symmetry, with entries $(1-c)/2,(1-c)/2,c$ and $0<c<1/2$. The implicit function theorem therefore supplies $a(\varepsilon)$ near zero giving **exactly** zero displacement. Regularity of $U$ persists for $W$; the tilt makes $W(0)$ and $W(2\pi)$ nonparallel. Extending the formula a little past both parameters makes both visits interior.

## Depends on

- [Offsets and the path of curvature centres](offsets-and-centres.md)
- [Ordinary curvature of a space curve](../f-ry-milnor-theorem/curvature.md)

## Proof depends on

- [Implicit function theorem for the three displacement constraints](../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7#page=61), §6E, Lemma 6.11, Theorem 6.13, Exs. 6.14–6.16 and the annulus discussion, pp. 61–63; semisolutions p. 192. For 6.16 the hint compares osculating circles on the sphere. For 6.14 it suggests varying torsion; the perturbation above instead imposes the return by solving for zero displacement.
