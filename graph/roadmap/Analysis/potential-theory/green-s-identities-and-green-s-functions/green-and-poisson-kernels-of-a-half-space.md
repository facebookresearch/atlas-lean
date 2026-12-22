# Green's function and Poisson kernel of a half-space

In the upper half-space $H=\{x\in\mathbb R^n:x_n>0\}$, let $Rx=(x_1,\ldots,x_{n-1},-x_n)$. Write $\Phi$ for the free-space fundamental solution of $-\Delta$. For an interior pole $x\in H$, the Dirichlet Green's function is given by the following reflection formula; the expression is defined for distinct $x,y\in\overline H$:

$$
G_H(x,y)=\Phi(y-x)-\Phi(y-Rx)=\Phi(y-x)-\Phi(Ry-x).
$$

If $x\in H$ and $y\in\partial H$, the Poisson kernel, with respect to ordinary surface measure, is

$$
K_H(x,y)=-\partial_{\nu_y}G_H(x,y)
=\frac{2x_n}{s_{n-1}|x-y|^n},
$$

where $s_{n-1}$ is the area of the unit sphere and $\nu$ points out of $H$.

## Depends on

- [Free-space fundamental solution of the negative Laplacian](free-space-fundamental-solution.md)
- [Is Outward Unit Normal](../../../Biology/population-dynamics/species-interactions-and-chemostats/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md)
- [Normal Derivative](../../../Biology/population-dynamics/species-interactions-and-chemostats/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Unit sphere](../../../Geometry/convex-geometry/convex-bodies/ulam-s-floating-body-problem/s.md)

## Proof depends on

- [Gradient of the free-space fundamental solution](gradient-of-the-free-space-kernel.md)
- [The logarithm of the norm is harmonic on the punctured plane](../fundamental-solutions-of-the-laplacian/harmonic-on-nhd-log-norm-euclidean-space.md)
- [The Newtonian kernel is harmonic away from the origin](../fundamental-solutions-of-the-laplacian/harmonic-on-nhd-one-div-norm-pow-sub-two.md)

## Expansion

Attach harmonicity of the reflected-pole correction throughout the half-space in every stated dimension, including the one-dimensional linear profile off its pole (Driver, Proposition 43.2 and Notation 43.3, pp. 897–898; §43.3, p. 918).

## Related topics

- [Dirichlet Green's function from a harmonic correction](dirichlet-green-function.md) — the harmonic-correction construction on a bounded region.
- [Decay of bounded harmonic extensions of Schwartz data in a half-space](../harmonic-extension-to-a-half-space/exists-abs-le-inv-one-add-abs-of-harmoni.md) — a decay estimate for extensions in a three-dimensional half-space.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego, June 9, 2003, Chapter 43, Proposition 43.2 and Notation 43.3, pp. 897–898; §43.3, Theorem 43.31 (kernel formulas and their calculation), p. 918.
