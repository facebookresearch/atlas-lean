# Dirichlet Green's function from a harmonic correction

Let $U$ be the interior of a compact region $\overline U\subset\mathbb R^n$ with $C^2$ boundary. Fix a pole $x\in U$ and let $\Phi$ denote the free-space fundamental solution of $-\Delta$. Suppose $h_x\in C^2(U)\cap C^1(\overline U)$ is harmonic in $U$ and has boundary values $h_x(y)=\Phi(y-x)$ for $y\in\partial U$. The Dirichlet Green's function with pole $x$ is defined away from that pole by

$$
G_U(x,y)=\Phi(y-x)-h_x(y),\qquad y\in\overline U\setminus\{x\}.
$$

## Depends on

- [Free-space fundamental solution of the negative Laplacian](free-space-fundamental-solution.md)
- [Domain with $C^k$ boundary](../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [Compact space](../../../Topology/topological-spaces/neighbourhood-filters-and-limits/compact-space.md)
- [Interior of a subset](../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Continuous derivatives up to the boundary](differentiability-up-to-the-boundary.md)
- [Is Harmonic On](../../not-yet-classified/amr22-problem3027/is-harmonic-on.md)

## Related topics

- [Planar Dirichlet inner product and Green's function](../../../Probability/random-fields/gaussian-free-field/continuum-dirichlet-inner-product-and-green-function.md) — the planar Green function in the normalization used for the Gaussian free field.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego, June 9, 2003, §43.2, Notation 43.27 and equations (43.29)–(43.30), p. 914.
