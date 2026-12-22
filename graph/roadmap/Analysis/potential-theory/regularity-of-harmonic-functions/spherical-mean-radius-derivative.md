# Radius derivative of the spherical mean

Let $n\ge 1$ be an integer, let $\Omega\subseteq\mathbb R^n$ be open, and let $u:\Omega\to\mathbb R$ be twice continuously differentiable. Fix $x\in\Omega$ and $R>0$ with $\overline{B(x,R)}\subseteq\Omega$, where $B(x,r)$ is the open Euclidean ball. For $0<r<R$, let $M_x(r)$ be the spherical mean of $u$ on $\partial B(x,r)$, namely $\bigl(\int_{\partial B(x,r)}u(y)\,dS(y)\bigr)/|\partial B(x,r)|$, where $dS$ is surface measure and $|\partial B(x,r)|$ is its total mass on the sphere. For $n=1$, $dS$ is counting measure on the two endpoints, so $M_x(r)=(u(x-r)+u(x+r))/2$. Then $M_x$ is differentiable on $(0,R)$, and for every $0<r<R$,

$$
M_x'(r)=\frac{1}{|\partial B(x,r)|}\int_{B(x,r)}\Delta u(y)\,dy.
$$

Here $dy$ is $n$-dimensional Lebesgue measure and $\Delta u=\sum_{j=1}^n\partial^2u/\partial y_j^2$ is the Euclidean Laplacian.

## Depends on

- [Closure of a subset](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Spherical mean](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/spherical-mean.md)
- [Surface measure on the boundary](../../../Biology/biophysics/active-matter-and-continuum-mechanics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Green's first identity](../green-s-identities-and-green-s-functions/first-green-identity.md)

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Department of Mathematics, Aalto University, 2025 edition, [§4.9, proof of Theorem 4.45, pp. 128–129](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=131); p. 128 for the one-dimensional endpoint average.
