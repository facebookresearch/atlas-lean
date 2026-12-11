# Spacetime source of the two one-sided Schrödinger kernels

For $k>0$ and $d\ge1$, write $G_t$ for the free kernel with evolution equation $\partial_tG_t=ik\Delta_xG_t$ and spatial trace $\delta_0$ at $t=0$. Its forward restriction is $H^+=G_t$ for $t>0$ and zero for $t<0$. Its backward restriction is $H^-=-G_t$ for $t<0$ and zero for $t>0$. Interpret these as spacetime distributions by pairing in space first, then integrating in time on the indicated half-line. Both solve

$$(\partial_t-ik\Delta_x)H^+=(\partial_t-ik\Delta_x)H^-=\delta_{(0,0)}.$$

Here the spacetime delta evaluates a test at $x=0,t=0$. The minus sign on the negative-time kernel is essential; the value assigned at $t=0$ in the integral does not affect the distribution.

## Depends on

- [Test function on an open set](../../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): use real test functions or extend the pairing complex linearly; there is no Hermitian conjugation in the distributional pairing.
- [The full derivative of a distribution](../../../distributions/distributional-derivatives/exists-fderiv-distribution.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Proof depends on

- [Two-sided delta trace of the free Schrödinger kernel](two-sided-delta-trace-of-the-free-schrodinger-kernel.md): truncate time at $+\varepsilon$ or $-\varepsilon$. After cancellation of the interior terms the surviving pairing has a plus sign on either ray: the reversed boundary orientation for $t<0$ is offset by the minus in $H^-$. As the cut approaches zero, the trace yields the spacetime test value at the origin.
- [Free Schrödinger propagator and dispersive $L^1$ to $L^\infty$ decay](../free-schrodinger-propagator-dispersive-decay.md): away from the time cut the free equation holds; transferring the spatial Laplacian to the compactly supported test uses two integrations by parts.
- [Fourier transform on the Schwartz space](../../fourier-transform/fourier-transform-clm.md): for a smooth spacetime test $\Phi$, its spatial Fourier transforms at times near zero have uniformly rapid decay (integrate by parts in space on its fixed compact support). Their values converge pointwise to the transform at time zero.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the common integrable spatial Fourier majorant justifies the time-dependent trace test and bounds the half-line pairing near zero; no absolute spacetime integrability of the bare kernel is assumed.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=354), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.3.4, (11.3.15)–(11.3.17), p. 344; Definition 11.1.8 of the distribution derivative, p. 334, Definition 11.1.10 of the direct product, p. 335, and Definition 11.3.2 of fundamental solution, p. 345.
