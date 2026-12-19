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

- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Dirichlet Green's function from a harmonic correction](dirichlet-green-function.md)
- [Free-space fundamental solution of the negative Laplacian](free-space-fundamental-solution.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Unit sphere](../../../Geometry/convex-geometry/convex-bodies/ulam-s-floating-body-problem/s.md)
- [Is Outward Unit Normal](../../../Biology/population-dynamics/species-interactions-and-chemostats/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md)
- [Normal Derivative](../../../Biology/population-dynamics/species-interactions-and-chemostats/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)

## Proof depends on

- [Gradient of the free-space fundamental solution](gradient-of-the-free-space-kernel.md)
- [The logarithm of the norm is harmonic on the punctured plane](../fundamental-solutions-of-the-laplacian/harmonic-on-nhd-log-norm-euclidean-space.md)
- [The Newtonian kernel is harmonic away from the origin](../fundamental-solutions-of-the-laplacian/harmonic-on-nhd-one-div-norm-pow-sub-two.md)

## Expansion

Attach harmonicity of the translated and rescaled exterior-pole correction in all stated dimensions, including the one-dimensional profile, and the constant correction for a central pole (Driver, pp. 898, 904, 922–923).

## Related topics

- [Dirichlet problem on a disc](../poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md) — the Dirichlet problem on a planar disc.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego, June 9, 2003, Chapter 43, Proposition 43.2 and Notation 43.3, pp. 897–898; §43.4, reflected-pole construction, equation (43.37), p. 922, and kernel formulas in Theorem 43.32, p. 923; §43.1, proof of Theorem 43.12 for the central pole, p. 904.
