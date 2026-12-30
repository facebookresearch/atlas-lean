# Weak Fourier series of a periodic tempered distribution

Hunter and Nachtergaele state the following reconstruction in the symmetric normalization (not read; unverified).

Let $T$ be a continuous complex-linear functional on the Schwartz space $\mathcal S(\mathbb R)$ such that $\langle T,\varphi(\cdot+2\pi)\rangle=\langle T,\varphi\rangle$ for every Schwartz test $\varphi$. Then there exist complex coefficients $a_n$ indexed by $n\in\mathbb Z$, a constant $C>0$ and a nonnegative integer $d$ such that

$$
|a_n|\le C(1+n^2)^{d/2},\qquad
T=\frac{1}{\sqrt{2\pi}}\sum_{n\in\mathbb Z}a_n e^{inx}.
$$

The series is understood in the weak-star topology: for every Schwartz test $\varphi$ the symmetric partial sums paired with $\varphi$ converge to $\langle T,\varphi\rangle$. The exponential $e^{inx}$ acts by integration against $\varphi$ with Lebesgue measure and no conjugation.

## Depends on

- [Regular tempered distributions of polynomially weighted integrable functions](../tempered-distributions/definitions-and-examples/regular-tempered-distribution.md)
- [Tempered distribution](../tempered-distributions/definitions-and-examples/tempered-distribution.md)
- [Schwartz functions and their seminorm topology](../tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Continuous dual of a topological module](../../../Topology/topological-modules/dual-space.md)
- [Weak-star topology on the continuous dual](../../../Topology/topological-modules/weak-star-topology.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Smooth partitions of unity subordinate to a finite open cover](../test-function-partition-of-unity.md), for a nonnegative bump equal to one on a period interval
- [Summing translates gives a periodic function](../../../Topology/function-spaces/periodization-of-continuous-functions/summing-translates-gives-a-periodic-function.md)
- [A summable bound on the derivatives](../../calculus-in-normed-spaces/smooth-maps/termwise-differentiation-of-series/a-summable-bound-on-the-derivatives.md), for the translates after multiplication by a fixed local cutoff
- [Translation, modulation, and time-frequency shift operators](../../harmonic-analysis/time-frequency-representations/time-frequency-shift-operators.md)
- [The Schwartz space is complete](../tempered-distributions/definitions-and-examples/schwartz-space-is-complete.md), for convergence in the Schwartz seminorms
- [Fourier coefficients of a sum of integer translates](fourier-coefficients-of-an-integer-periodization.md), with $f(t)=\varphi(2\pi t)$
- [Compactly supported distributions and finite order](../oscillatory-integrals-and-kernels/compactly-supported-distributions.md)
- [Uniform convergence of the Fourier series of a $C^1$ periodic function](../../harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/has-sum-fourier-series-of-has-deriv-at.md)
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md)

## Expansion

- Construct a smooth compactly supported cutoff whose translates by multiples of $2\pi$ sum to one. Justify periodization of each Schwartz test, including convergence of the differentiated series on compact sets, and show that multiplying the periodized test by the cutoff recovers the original pairing with $T$.
- Establish the finite-order bound for the localized pairing, convergence of the Fourier sums in the required derivative norms and conversion of the unit-period coefficients to the symmetric normalization.

## Sources

- J. K. Hunter and B. Nachtergaele, *Applied Analysis*, Chapter 11, §11.3, Example 11.16, p. 297, §11.4, (11.11), p. 298, and §11.11, p. 320, after (11.46), for the coefficient bound and reconstruction on Schwartz tests (not read; unverified).
- For comparison on compactly supported tests only: S. Dyatlov, *Lecture notes for 18.155: distributions, elliptic regularity, and applications to PDEs*, Massachusetts Institute of Technology, 1 December 2026, §11.2.6, (11.55)–(11.57), pp. 134–135 (not read; unverified).
