# Recovery from Dirichlet data and the Laplacian

Let $U$ be the interior of a compact region $\overline U\subset\mathbb R^n$ with $C^2$ boundary. Let $u\in C^2(U)\cap C^1(\overline U)$ be real-valued with $\Delta u\in L^1(U)$, and fix $x\in U$. Suppose the Dirichlet Green's function $G_U(x,\cdot)$ is obtained by subtracting a harmonic correction in $C^2(U)\cap C^1(\overline U)$ with the same boundary values as the free-space kernel at $x$. Then

$$
u(x)=-\int_U G_U(x,y)\,\Delta u(y)\,dy
     -\int_{\partial U}u(y)\,\partial_{\nu_y}G_U(x,y)\,dS(y).
$$

The second integral uses surface measure and the outward normal derivative with respect to $y$.

## Depends on

- [Dirichlet Green's function from a harmonic correction](dirichlet-green-function.md)
- [Domain with $C^k$ boundary](../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [Interior of a subset](../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Continuous derivatives up to the boundary](differentiability-up-to-the-boundary.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Normal derivative along a defining function](../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/normal-deriv.md) — the outward unit vector is the normalized gradient of a defining function negative inside the region.
- [Normal Derivative](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)
- [Surface measure on the boundary](../../../Biology/biophysics/active-matter-and-continuum-mechanics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Free-space fundamental solution of the negative Laplacian](free-space-fundamental-solution.md)
- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)

## Proof depends on

- [Representation formula with a harmonic correction](representation-with-a-harmonic-correction.md)

## Related topics

- [Uniqueness for the Dirichlet problem for Poisson's equation](../maximum-principle-for-harmonic-functions/eq-on-closure-of-neg-laplacian-eq.md) — uniqueness from the same interior and boundary data.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego, June 9, 2003, §43.1, Remark 43.11, equation (43.17), p. 904, with the hypotheses of Corollary 43.6, p. 902; §43.2, equation (43.31), p. 914.
- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), UC Davis, June 18, 2014, §1.10.3, p. 16 (outward unit normal in boundary graph coordinates).
