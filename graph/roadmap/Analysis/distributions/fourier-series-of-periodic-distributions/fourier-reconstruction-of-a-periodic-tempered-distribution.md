# Fourier reconstruction of a periodic tempered distribution

Let $T$ be a tempered distribution on the real line: a continuous complex-linear functional on the smooth tests $\varphi$ for which every seminorm $\sup_x |x^j\varphi^{(k)}(x)|$ is finite. Suppose $T$ has period $2\pi$, meaning that $\langle T,\varphi(\cdot+2\pi)\rangle=\langle T,\varphi\rangle$ for every such test. Then there are complex coefficients $a_n$, indexed by $n\in\mathbb Z$, and constants $C>0$, $d\in\mathbb N$ such that

$$
|a_n|\le C(1+n^2)^{d/2},\qquad
T=\frac{1}{\sqrt{2\pi}}\sum_{n\in\mathbb Z}a_n e^{inx}.
$$

The series represents $T$ in the weak-star topology: for every Schwartz test $\varphi$, pairing the symmetric partial sums with $\varphi$ gives a scalar limit equal to $\langle T,\varphi\rangle$. The exponential acts by integration against $\varphi$, without complex conjugation.

## Depends on

- [Regular tempered distributions of polynomially weighted integrable functions](../tempered-distributions/definitions-and-examples/regular-tempered-distribution.md)
- [Tempered distribution](../tempered-distributions/definitions-and-examples/tempered-distribution.md)
- [Schwartz functions and their seminorm topology](../tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Continuous dual of a topological module](../../../Topology/topological-modules/dual-space.md)
- [Weak-star topology on the continuous dual](../../../Topology/topological-modules/weak-star-topology.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Translation, modulation, and time-frequency shift operators](../../harmonic-analysis/time-frequency-representations/time-frequency-shift-operators.md): translations preserve the Schwartz test space. Periodicity permits combining contributions from translated periods when testing the distribution.
- [Compactly supported distributions and finite order](../oscillatory-integrals-and-kernels/compactly-supported-distributions.md): localize by a fixed smooth compactly supported $\chi$ with $\sum_{m\in\mathbb Z}\chi(x-2\pi m)=1$. The finite-order estimate on $\chi T$ bounds its pairings with $e^{-inx}$ by a polynomial in $|n|$, giving the coefficient bound in either normalization.
- [Uniform convergence of the Fourier series of a $C^1$ periodic function](../../harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/has-sum-fourier-series-of-has-deriv-at.md): periodize the test and expand it on the circle. Each derivative of the periodized test is smooth; apply Fourier convergence also to those derivatives up to the finite order needed for the localized pairing.
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md): polynomial growth of the coefficients and rapid decay of the transform of a Schwartz test give absolute convergence of the tested scalar series.

## Expansion

Attach the cutoff and periodization step identifying the localized Fourier-series pairing with the original pairing on every Schwartz test (Hunter–Nachtergaele, §11.11, p. 320; compare Dyatlov, §11.2.6, pp. 134–135, for compactly supported tests).

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 11](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=34), §11.11, p. 320, the paragraph following (11.46), the coefficient growth estimate, and the final Fourier-series display before §11.12; §11.3, Example 11.16, p. 297, for translation, and §11.4, (11.11), p. 298, for convergence on tests.
- Semyon Dyatlov, [*Lecture notes for 18.155: distributions, elliptic regularity, and applications to PDEs*](https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=133), 1 December 2026, §11.2.6, (11.55)–(11.57) and the discussion continuing from p. 134 to p. 135, for the cutoff definition of the usual torus coefficients and reconstruction on compactly supported tests. The usual coefficients multiply the exponentials directly; the displayed series uses Hunter–Nachtergaele’s symmetric normalization.
