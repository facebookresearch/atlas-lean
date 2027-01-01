# Clemens’s deformation retraction onto the central fibre

Let $f:\mathcal X\to\Delta$ be a proper flat holomorphic map onto the
complex unit disc, smooth over $\Delta^*=\Delta\setminus\{0\}$. Suppose
$\mathcal X$ is a smooth complex manifold of dimension $n+1$, $n\ge 0$,
and either $f$ is projective or $\mathcal X$ is Kähler. Assume that
$X_0=f^{-1}(0)$ is a reduced simple normal crossings divisor: its components
are smooth and near each point of $X_0$ the map is $f=z_1\cdots z_r$ in
local coordinates, with $1\le r\le n+1$.

According to [C. H. Clemens, *Degeneration of Kähler manifolds* (§§4–5)][clemens1977degeneration] (not read; unverified),
for all sufficiently small $\epsilon>0$ the central fibre is a deformation
retract of the closed tube $M=f^{-1}(\{|t|\le\epsilon\})$. That is, there
is a continuous map $h:[0,1]\times M\to M$ with

$$
h(0,x)=x,\qquad h(1,x)\in X_0\quad(x\in M),\qquad
h(s,x)=x\quad(s\in[0,1],\ x\in X_0).
$$

## Depends on

- [Semistable degeneration](semistable-degeneration-and-steenbrink-complex.md)
- [Homotopy relative to a subspace](../../../Topology/algebraic-topology/homotopy-theory/homotopy-relative-to-a-subspace.md)

## Proof depends on

- [Local products for smooth proper submersions](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/submersions/local-products-for-smooth-proper-submersions.md)
- [A CW subcomplex is a cofibration](../../../Topology/algebraic-topology/homotopy-theory/cw-pair-cofibration.md)
- [Deformation retraction for a cofibration that is a homotopy equivalence](../../../Topology/not-yet-classified/relative-homotopy-inverse/exists-deformation-retraction.md)

## Expansion

- A triangulation of the closed tube $M$ with $X_0$ as a subcomplex.
- The inclusion $X_0\hookrightarrow M$ is a homotopy equivalence.

## Sources

- [C. H. Clemens, *Degeneration of Kähler manifolds* (Duke Math. J. 44, 1977, §§4–5)][clemens1977degeneration] (not read; unverified).

[clemens1977degeneration]: https://doi.org/10.1215/S0012-7094-77-04410-6
