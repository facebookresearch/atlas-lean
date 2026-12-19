# Single and double layers of harmonic boundary data

Let $\Omega\subset\mathbb R^n$, $n\ge2$, be a bounded open set with smooth boundary, and let $u\in C^2(\overline\Omega)$ be real and harmonic in $\Omega$. Write $\nu(y)$ for the unit normal pointing out of $\Omega$, $dS$ for surface measure, and $\Phi$ for the free-space fundamental solution normalized by $-\Delta\Phi=\delta_0$.

For $x\notin\partial\Omega$, the **single-layer potential** with density $\partial_\nu u$ and the **double-layer potential** with density $u|_{\partial\Omega}$ are, respectively,

$$
 S_u(x)=\int_{\partial\Omega}\Phi(y-x)\,\partial_\nu u(y)\,dS(y),\qquad
 D_u(x)=\int_{\partial\Omega}u(y)\,\partial_{\nu_y}\Phi(y-x)\,dS(y).
$$

Here $\partial_{\nu_y}\Phi(y-x)=\nu(y)\cdot\nabla_y\Phi(y-x)$. This convention defines $D_u$ without a leading minus sign.

## Depends on

- [Domain with `Cᵏ` boundary](../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [Continuous derivatives up to the boundary](differentiability-up-to-the-boundary.md)
- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Free-space fundamental solution of the negative Laplacian](free-space-fundamental-solution.md)
- [Normal Derivative](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)
- [Surface measure on the boundary](../../../Biology/biophysics/active-matter-and-continuum-mechanics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§4.6, Remark 4.27(2), p. 119](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=122) (the two layers in (4.28)); [Theorem 4.25, p. 118](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=121) (boundary regularity and outward normal), [§4.4, Definition 4.16, p. 108](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=111) (normalization).
