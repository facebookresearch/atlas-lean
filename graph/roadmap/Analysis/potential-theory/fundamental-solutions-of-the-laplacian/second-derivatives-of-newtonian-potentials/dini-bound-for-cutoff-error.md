# Dini bound for the local error in a cutoff derivative

Let $n\ge3$ be an integer and let $v_n$ be the volume of the Euclidean unit ball. Set $G(z)=|z|^{2-n}/[n(2-n)v_n]$ for $z\ne0$ and put $K_i(z)=(\partial_iG)(z)$ for $1\le i\le n$ and $z\ne0$. Let $\eta:[0,\infty)\to\mathbb R$ be smooth up to $0$, with $\eta=0$ on $[0,1]$, $\eta=1$ on $[2,\infty)$, and $0\le\eta'(s)\le2$ for $1\le s\le2$. For $\varepsilon>0$ set $K_i^\varepsilon(z)=K_i(z)\eta(|z|/\varepsilon)$ for $z\ne0$ and $K_i^\varepsilon(0)=0$.

For $x\in\mathbb R^n$ and $r>0$, write $B_r(x)=\{y\in\mathbb R^n:|x-y|<r\}$. Suppose $f:B_{2\varepsilon}(x)\to\mathbb R$ is Lebesgue measurable and a nonnegative measurable function $m:(0,2\varepsilon)\to[0,\infty)$ satisfies $|f(y)-f(x)|\le m(|x-y|)$ for $0<|x-y|<2\varepsilon$ and $\int_0^{2\varepsilon}m(r)\,dr/r<\infty$. There is a constant $C_n>0$ depending only on $n$ such that, for all such choices and all $1\le i,j\le n$,

$$
\int_{B_{2\varepsilon}(x)\setminus\{x\}}\big|(\partial_j(K_i-K_i^\varepsilon))(x-y)\,[f(y)-f(x)]\big|\,dy
\le C_n\int_0^{2\varepsilon}\frac{m(r)}{r}\,dr.
$$

Here $dy$ and $dr$ denote Lebesgue measures, and $\partial_j$ acts on the kernel argument.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Volume of the unit ball](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/unit-ball-volume.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

None.

## Sources

- J. Hulshof, *Elliptic and Parabolic Equations*, Vrije Universiteit Amsterdam lecture notes (PDF compiled 7 October 2007), §3, [proof of Theorem 3.4, pp. 18–19](https://www.math.vu.nl/~jhulshof/NOTES/ellpar.pdf#page=18), kernel bounds and radial estimate for the cutoff error.
