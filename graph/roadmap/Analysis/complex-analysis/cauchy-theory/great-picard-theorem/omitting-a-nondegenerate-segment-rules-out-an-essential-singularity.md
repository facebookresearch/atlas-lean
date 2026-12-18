# Omitting a nondegenerate segment rules out an essential singularity

Let $f$ be holomorphic on $0<|z-p|<r$ with an essential singularity at $p$. For every $0<s\le r$ and distinct $a,b\in\mathbb C$, the image of $0<|z-p|<s$ meets the straight segment $[a,b]=\{a+t(b-a):0\le t\le1\}$. In the whole-plane version, an entire function whose image misses such a segment is constant.

The endpoints must be distinct. The assertions concern meeting the segment somewhere, not taking every value on it.

## Depends on

- [Essential isolated singularity](is-essential-isolated-singularity-at.md): the function near the puncture has neither a finite limit nor modulus tending to infinity.
- [Entire functions](../../entire-functions/growth-of-entire-functions-along-continua/entire.md): in the whole-plane assertion the function is holomorphic everywhere in the plane.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): each tested disc has positive radius, and its center is excluded.

## Proof depends on

- [Joukowski map on the circle](../../../../Physics/fluid-mechanics/inviscid-flow/thin-airfoil-theory/ideal-airfoil-models/joukowski-circle.md): use the affine change $T(w)=4(w-a)/(b-a)-2$ to send $[a,b]$ to $[-2,2]$. The map $J(v)=v+1/v$ on $0<|v|<1$ takes this punctured disc bijectively onto $\mathbb C\setminus[-2,2]$. Indeed, $J(v)=y$ means $v^2-yv+1=0$. The two roots counted with multiplicity have product one. A unit root gives $y=2\cos\theta$, and for each $y\in[-2,2]$ both roots are $e^{\pm i\theta}$ with $2\cos\theta=y$. Off the segment the roots are distinct and exactly one lies in the punctured disc.
- [An injective holomorphic map is biholomorphic onto its image](../../geometric-function-theory/injective-holomorphic-maps/is-biholomorphic-on-image-of-inj-on.md): $J$ is holomorphic and injective on that disc, so its inverse $H$ on the slit complement is holomorphic with $0<|H|<1$. If $f$ misses the segment, $h=H\circ T\circ f$ is bounded and holomorphic on its domain, and $T(f)=h+1/h$ there.
- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../isolated-singularities/riemann-removable-singularity.md): if the segment is missed on a punctured disc, $h$ extends holomorphically to $p$. If $h(p)\ne0$, then $h+1/h$ and hence $f$ extend across $p$. If $h(p)=0$, then $|1/h|\to\infty$ while $h\to0$, so $|f|\to\infty$. Neither alternative permits an essential singularity.
- [An entire function of sublinear growth is constant](../../entire-functions/liouville-type-theorems/exists-const-of-differentiable-of-tendst.md): if the segment is missed on the whole plane, $h$ is bounded and entire. In particular $h(z)/z\to0$ at infinity, so $h$ is constant. Since $T(f)=J(h)$ and $T$ is injective, $f$ is constant as well.

## Related topics

- [Great Picard theorem](great-picard.md): the stronger value-distribution theorem also implies the local assertion: a nondegenerate segment cannot consist entirely of exceptional values. The slit-coordinate proof does not require it.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=130), v1.10 (November 5, 2026). The punctured-disc assertion is posed as an exercise in Exercise 5.2.24, §5.2, printed p. 130, and the entire-function assertion is posed as an exercise in Exercise 3.3.31, §3.3, p. 80. Both hints refer to the biholomorphism from the punctured unit disc onto the slit plane, which is posed as an exercise in Exercise 2.2.17, §2.2, printed p. 37, and proved above. A segment here has positive length; for a singleton the zero-free example $e^{1/z}$ following Definition 5.2.6, p. 128, shows why the local assertion would fail.
