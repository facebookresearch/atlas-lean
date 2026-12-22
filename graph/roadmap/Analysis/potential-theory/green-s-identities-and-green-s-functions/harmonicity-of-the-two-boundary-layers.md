# Harmonicity of the two boundary layers off the boundary

Let $\Omega\subset\mathbb R^n$, $n\ge2$, be bounded and open with smooth boundary. For real $u\in C^2(\overline\Omega)$ harmonic in $\Omega$, form the single layer $S_u$ of its outward normal derivative and the double layer $D_u$ of its boundary values using the fundamental solution $\Phi$ of $-\Delta$.

Each layer is harmonic in the evaluation variable $x$, both in $\Omega$ and in $\mathbb R^n\setminus\overline\Omega$. At every interior point $x\in\Omega$ they represent $u$ by $u(x)=S_u(x)-D_u(x)$.

For the constant function $u=1$, the single layer vanishes. With the same outward normal and any pole $x\in\Omega$, the interior identity reads

$$
 -\int_{\partial\Omega}\nabla_y\Phi(y-x)\cdot\nu(y)\,dS(y)=1.
$$

## Depends on

- [Single and double layers of harmonic boundary data](single-and-double-layers-of-harmonic-data.md)
- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Continuous derivatives up to the boundary](differentiability-up-to-the-boundary.md)
- [Free-space fundamental solution of the negative Laplacian](free-space-fundamental-solution.md)
- [Normal Derivative](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)
- [Surface measure on the boundary](../../../Biology/biophysics/active-matter-and-continuum-mechanics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)

## Proof depends on

- [Green's representation formula with the free-space kernel](representation-by-the-free-space-kernel.md): the volume term vanishes for harmonic data; for constant data the single-layer density also vanishes.
- [The logarithm of the norm is harmonic on the punctured plane](../fundamental-solutions-of-the-laplacian/harmonic-on-nhd-log-norm-euclidean-space.md): the planar kernel is harmonic away from the pole.
- [The Newtonian kernel is harmonic away from the origin](../fundamental-solutions-of-the-laplacian/harmonic-on-nhd-one-div-norm-pow-sub-two.md): the higher-dimensional kernel is harmonic away from the pole.
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): on a neighborhood separated from the compact boundary, kernel derivatives are uniformly bounded. Thus the Laplacian in $x$ passes through each integral; for the double layer it also commutes with the derivative in $y$ at fixed $y$ and normal direction.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§4.6, Remarks 4.27(2)–(4), p. 119](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=122), including (4.28), off-boundary harmonicity and the constant-data specialization. The underlying representation is [Theorem 4.25, (4.26), p. 118](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=121).
