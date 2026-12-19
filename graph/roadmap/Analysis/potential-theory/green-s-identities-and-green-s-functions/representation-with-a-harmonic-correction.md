# Representation formula with a harmonic correction

Let $U$ be the interior of a compact region $\overline U\subset\mathbb R^n$ with $C^2$ boundary. Let $u\in C^2(U)\cap C^1(\overline U)$ be real-valued with $\Delta u\in L^1(U)$, and fix $x\in U$. Suppose $h\in C^2(U)\cap C^1(\overline U)$ is harmonic in $U$. Add $h$ to the free-space kernel of $-\Delta$ at $x$, setting $F(y)=\Phi(y-x)+h(y)$ for $y\ne x$. Then

$$
u(x)=\int_{\partial U}\bigl(F\,\partial_\nu u-u\,\partial_\nu F\bigr)\,dS
     -\int_U F(y)\,\Delta u(y)\,dy,
$$

with outward normal derivatives in $y$ and boundary surface measure $dS$.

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
- [Surface measure on the boundary](../../../Biology/biophysics/active-matter-and-continuum-mechanics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Free-space fundamental solution of the negative Laplacian](free-space-fundamental-solution.md)
- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)

## Proof depends on

- [Green's representation formula with the free-space kernel](representation-by-the-free-space-kernel.md)
- [Green's second identity](second-green-identity.md)

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego, June 9, 2003, Chapter 43, Corollary 43.6, equations (43.11)–(43.12), p. 902; Theorem 43.5, p. 899.
- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), UC Davis, June 18, 2014, §1.10.3, p. 16 (outward unit normal in boundary graph coordinates).
