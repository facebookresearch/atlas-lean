# A logarithmic normal slope for the harmonic extension of an exponential cusp

The unique bounded real harmonic function on the right half-plane $x>0$, continuous up to the boundary with $u(0,y)=g(y)=e^{-|y|}$, is

$$
u(x,y)=\frac{2}{\pi}\int_0^\infty\frac{e^{-xk}\cos(ky)}{1+k^2}\,dk.
$$

Although $g$ is Lipschitz, the extension is not Lipschitz in the inward normal direction at the origin. More precisely, as $x\downarrow0$,

$$
\partial_x u(x,0)=-\frac{2}{\pi}\log(1/x)+O(1),\qquad
\sup_{y\in\mathbb R}|u(x,y)-g(y)|=1-u(x,0)=\frac{2}{\pi}x\log(1/x)+O(x).
$$

Thus the cusp itself realizes the uniform error in the boundary trace.

## Depends on

- [Poisson extension of bounded continuous data on a half-space](../green-s-identities-and-green-s-functions/poisson-extension-on-a-half-space.md)
- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Bounded functions](../../partial-differential-equations/singularity-formation-for-the-euler-equations/is-bounded-fun.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Green's function and Poisson kernel of a half-space](../green-s-identities-and-green-s-functions/green-and-poisson-kernels-of-a-half-space.md)
- [Weak maximum principle for harmonic functions](../maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Expansion

A good expansion links:

- a page for the Fourier cosine representation $e^{-|y|}=\frac{2}{\pi}\int_0^\infty\frac{\cos(ky)}{1+k^2}\,dk$, via the [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md);
- a page for the uniqueness of a bounded harmonic function on a half-plane, continuous up to the boundary, with given boundary values, using the [weak maximum principle](../maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md);
- a page for the asymptotics $\int_0^\infty\frac{k\,e^{-xk}}{1+k^2}\,dk=\log(1/x)+O(1)$ as $x\downarrow0$;
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md), for harmonicity of the integral formula.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=217), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), for the setting: the Dirichlet problem for Laplace's equation on a half-plane, §5.3.3, (5.3.18)–(5.3.19), p. 200, and the problem of finding the bounded solution with the datum $e^{-|y|}$, posed as an exercise in the Problems to §5.3, Problem 6, printed p. 207. The main result is derived here.
