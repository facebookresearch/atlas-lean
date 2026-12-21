# Green's function and Poisson kernel of a ball

Fix $r>0$ and put $B=\{x\in\mathbb R^n:|x|<r\}$. Write $\Phi(z)=a(|z|)$ for the radial free-space kernel of $-\Delta$. For distinct $x,y\in B$, the Dirichlet Green's function is

$$
G_B(x,y)=a(|x-y|)-a\!\left(\sqrt{r^2-2x\cdot y+\frac{|x|^2|y|^2}{r^2}}\right).
$$

For $x\in B$ and $y\in\partial B$, the Poisson kernel with respect to surface measure is

$$
K_B(x,y)=-\partial_{\nu_y}G_B(x,y)=\frac{r^2-|x|^2}{r\,s_{n-1}|x-y|^n}.
$$

Here $s_{n-1}$ is the area of the unit sphere and $\nu$ is the outward unit normal.

## Depends on

- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [The dot product with a fixed vector](../../real-functions/multivariable-calculus/gradient/dot-l.md)
- [Real square root](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Dirichlet Green's function from a harmonic correction](dirichlet-green-function.md)
- [Free-space fundamental solution of the negative Laplacian](free-space-fundamental-solution.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Unit sphere](../../../Geometry/convex-geometry/convex-bodies/ulam-s-floating-body-problem/s.md)
- [Is Outward Unit Normal](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md)
- [Normal Derivative](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)

## Proof depends on

- [The radial formula for sphere inversion](../../../Geometry/euclidean-geometry/inversion/inversion-in-a-sphere/radial-formula.md)
- [Distance of an inverse point from the centre](../../../Geometry/euclidean-geometry/inversion/inversion-in-a-sphere/distance-to-centre.md)
- [Distance between two inverse points](../../../Geometry/euclidean-geometry/inversion/inversion-in-a-sphere/distance-between-inverse-points.md)
- [Euclidean Laplacian in terms of the radial profile](../fundamental-solutions-of-the-laplacian/laplacian-in-terms-of-the-radial-profile.md) — the radial Laplacian in dimension one.
- [The logarithm of the norm is harmonic on the punctured plane](../fundamental-solutions-of-the-laplacian/harmonic-on-nhd-log-norm-euclidean-space.md)
- [The Newtonian kernel is harmonic away from the origin](../fundamental-solutions-of-the-laplacian/harmonic-on-nhd-one-div-norm-pow-sub-two.md)
- [Linear combinations of harmonic functions are harmonic](../harmonic-functions-in-the-plane/laplacian-linear-combination-eq-zero.md)
- [A continuous affine map is smooth](../../calculus-in-normed-spaces/smooth-maps/smoothness-of-affine-maps-and-coordinates/a-continuous-affine-map-is-smooth.md)
- [Composition of continuously differentiable maps on sets](../../calculus-in-normed-spaces/smooth-maps/composition-on-sets.md)
- [An orthonormal-basis trace formula](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/laplacian-as-a-sum-of-second-derivatives/an-orthonormal-basis-trace-formula.md) — the Euclidean Laplacian.
- [Heine–Borel theorem](../../../Topology/metric-spaces/heine-borel.md) — compactness of the closed ball.
- [Continuity on a compact uniform space implies uniform continuity](../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)
- [Gradient of the free-space fundamental solution](gradient-of-the-free-space-kernel.md)
- [Strict derivative of the squared norm](../../hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md)
- [Directional derivative from the gradient](../../real-functions/multivariable-calculus/gradient/has-deriv-at-line-of-has-fderiv-at.md)

## Expansion

- The $C^2$ boundary of the ball and its outward unit normal.
- Harmonicity in $B$ and $C^1$ regularity on $\overline B$ of the translated and rescaled exterior-pole correction, including the one-dimensional and logarithmic profiles.
- The correction's outward normal derivative on the sphere and agreement with the free-space boundary data, including the value of the constant correction for a central pole.

## Related topics

- [Dirichlet problem on a disc](../poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md) — the Dirichlet problem on a planar disc.

## Sources

- Bruce K. Driver, *Analysis Tools with Applications*, part 2, UC San Diego, June 9, 2003, Chapter 43, Proposition 43.2 and Notation 43.3, pp. 897–898; §43.4, reflected-pole construction, equation (43.37), p. 922, and kernel formulas in Theorem 43.32, p. 923; §43.1, proof of Theorem 43.12 for the central pole, p. 904 (not read; unverified).
