# Two-sided delta trace of the free Schrödinger kernel

Let $d\ge1$ and $k>0$. For real $t\ne0$ the free kernel for $\partial_t-ik\Delta_x$ on $\mathbb R^d$ is

$$G_t(x)=(4\pi k|t|)^{-d/2}\exp\!\left(-i\,\operatorname{sgn}(t)\frac{d\pi}{4}+\frac{i|x|^2}{4kt}\right).$$

It converges to the spatial point mass at zero from either time direction: for every smooth compactly supported test $\phi$ on $\mathbb R^d$,

$$\lim_{t\to0^+}\int G_t(x)\phi(x)\,dx=\lim_{t\to0^-}\int G_t(x)\phi(x)\,dx=\phi(0).$$

This is a distributional trace; it is not a pointwise limit of the oscillatory kernel.

## Depends on

- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): use real test functions or extend the pairing complex linearly; there is no Hermitian conjugation in the distributional pairing.
- [Free Schrödinger propagator and dispersive $L^1$ to $L^\infty$ decay](../free-schrodinger-propagator-dispersive-decay.md): take the free propagator at time $kt$ with its signed principal-branch prefactor; the spatial kernel is even.

## Proof depends on

- [Fourier transform on the Schwartz space](../../fourier-transform/fourier-transform-clm.md): the Fourier transform of a smooth compactly supported spatial test is Schwartz, hence integrable.
- [Fourier inversion formula](../../fourier-transform/fourier-inv-fourier-eq.md): after passing to the limit in Fourier space, inversion at zero is evaluation of the test at the origin.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): with the linked $2\pi$ Fourier convention the scalar multiplier is $e^{-4\pi^2ikt|\xi|^2}$. Its modulus is one on either time ray, so the transformed test supplies a common integrable majorant.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=354), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.3.4, (11.3.15) and the following delta-trace assertion, p. 344; distributional convergence and the point mass in Definition 11.1.4 and Example 11.1.1, p. 332; one-dimensional phase convention (5.3.11)–(5.3.12), p. 199.
