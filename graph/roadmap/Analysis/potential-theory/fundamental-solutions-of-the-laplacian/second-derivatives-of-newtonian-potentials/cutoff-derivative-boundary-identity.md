# Boundary term for a cutoff Newtonian derivative

Let $n\ge 3$ be an integer, let $\Omega\subseteq\mathbb R^n$ be bounded and open, and let $f:\Omega\to\mathbb R$ be Lebesgue measurable and essentially bounded. Extend $f$ by zero outside $\Omega$. Write $v_n$ for the volume of the Euclidean unit ball and set $G(z)=|z|^{2-n}/[n(2-n)v_n]$ for $z\ne0$. For $1\le i\le n$ put $K_i(z)=(\partial_iG)(z)$ for $z\ne0$.

Let $\eta:[0,\infty)\to\mathbb R$ be smooth up to $0$, with $\eta=0$ on $[0,1]$, $\eta=1$ on $[2,\infty)$, and $0\le\eta'(s)\le2$ for $1\le s\le2$. For $\varepsilon>0$ define $K_i^\varepsilon(z)=K_i(z)\eta(|z|/\varepsilon)$ for $z\ne0$ and $K_i^\varepsilon(0)=0$. Define $v_{i,\varepsilon}(t)=\int_\Omega K_i^\varepsilon(t-y)f(y)\,dy$ for $t\in\mathbb R^n$, with $dy$ denoting Lebesgue volume.

Let $V\subseteq\mathbb R^n$ be bounded and open with smooth boundary and $\Omega\subseteq V$. On $\partial V$, let $\nu$ be the outward unit normal, $\nu_j$ its $j$th coordinate, and $dS$ the surface measure. If $x\in\Omega$ and the closure of the open ball $B_{2\varepsilon}(x)=\{y\in\mathbb R^n:|y-x|<2\varepsilon\}$ is contained in $\Omega$, then for every $1\le j\le n$,

$$
\partial_j v_{i,\varepsilon}(x)=\int_V (\partial_j K_i^\varepsilon)(x-y)\,[f(y)-f(x)]\,dy-f(x)\int_{\partial V}K_i(x-y)\nu_j(y)\,dS(y).
$$

The derivative of $K_i^\varepsilon$ acts on its argument.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Volume of the unit ball](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/unit-ball-volume.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Domain with `Cᵏ` boundary](../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [Is Outward Unit Normal](../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md)
- [Surface measure on the boundary](../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)

## Proof depends on

None.

## Sources

- J. Hulshof, *Elliptic and Parabolic Equations*, Vrije Universiteit Amsterdam lecture notes (PDF compiled 7 October 2007), §3, [proof of Theorem 3.4, p. 19](https://www.math.vu.nl/~jhulshof/NOTES/ellpar.pdf#page=19), integration by parts in the term proportional to $f(x)$.
