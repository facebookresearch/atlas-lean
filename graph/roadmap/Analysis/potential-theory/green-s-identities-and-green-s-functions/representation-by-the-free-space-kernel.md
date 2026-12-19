# Green's representation formula with the free-space kernel

Let $U$ be the interior of a compact region $\overline U\subset\mathbb R^n$ with $C^2$ boundary. Let $u\in C^2(U)\cap C^1(\overline U)$ be real-valued with $\Delta u\in L^1(U)$, and fix $x\in U$. Write $\Phi_x(y)=\Phi(y-x)$ for the free-space kernel of $-\Delta$ with pole $x$. Then

$$
u(x)=\int_{\partial U}\bigl(\Phi_x\,\partial_\nu u-u\,\partial_\nu\Phi_x\bigr)\,dS
     -\int_U\Phi_x(y)\,\Delta u(y)\,dy.
$$

Here $dS$ is surface measure and both normal derivatives are in the integration variable, pointing out of $U$.

## Depends on

- [Domain with $C^k$ boundary](../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [Interior of a subset](../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Continuous derivatives up to the boundary](differentiability-up-to-the-boundary.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Normal derivative along a defining function](../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/normal-deriv.md) — the outward unit vector is the normalized gradient of a defining function negative inside the region.
- [Normal Derivative](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Free-space fundamental solution of the negative Laplacian](free-space-fundamental-solution.md)

## Proof depends on

- [Green's second identity](second-green-identity.md)
- [Gradient of the free-space fundamental solution](gradient-of-the-free-space-kernel.md)
- [The logarithm of the norm is harmonic on the punctured plane](../fundamental-solutions-of-the-laplacian/harmonic-on-nhd-log-norm-euclidean-space.md)
- [The Newtonian kernel is harmonic away from the origin](../fundamental-solutions-of-the-laplacian/harmonic-on-nhd-one-div-norm-pow-sub-two.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Spherical averages converge to the center value](shrinking-sphere-average-limit.md)

## Expansion

In dimensions $n\ge 2$, use the shrinking-sphere average limit for the inner boundary term containing the normal derivative of the kernel. Attach the vanishing limit for the term containing the normal derivative of $u$ and the polar integration step used in Driver’s proof of Theorem 43.5, pp. 899–902. In dimension one, the inner boundary limits and harmonicity off the pole still need separate treatment (Driver, Theorem 43.5, pp. 899–902; Proposition 43.2 and Notation 43.3, pp. 897–898).

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego, June 9, 2003, Chapter 43, Proposition 43.2 and Notation 43.3, pp. 897–898; Chapter 43, Theorem 43.5, equation (43.8), p. 899, with the punctured-region proof on pp. 899–902.
- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), UC Davis, June 18, 2014, §1.10.3, p. 16 (outward unit normal in boundary graph coordinates).
