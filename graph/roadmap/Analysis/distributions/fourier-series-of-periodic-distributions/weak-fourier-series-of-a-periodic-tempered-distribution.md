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

- [A smooth cutoff whose translates sum to one](cutoff-whose-translates-sum-to-one.md), for $L=2\pi$
- [Pairing of a periodic tempered distribution with a periodization](pairing-of-a-periodic-tempered-distribution-with-a-periodization.md), for the pairing and the bound of finite order
- [The Fourier series of a smooth periodic function converges with all derivatives](../../harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/fourier-series-of-a-smooth-periodic-function.md)
- [Fourier coefficients of a sum of integer translates](fourier-coefficients-of-an-integer-periodization.md), with $f(t)=\varphi(2\pi t)$

## Expansion

The steps of the proof have pages, listed above: the cutoff, the periodization of the tests, the bound of finite order and the convergence of the Fourier sums with all derivatives. It remains to compare the statement and the normalization with Example 11.16 and the text after (11.46) of the cited book.

## Sources

- J. K. Hunter and B. Nachtergaele, *Applied Analysis*, Chapter 11, §11.3, Example 11.16, p. 297, §11.4, (11.11), p. 298, and §11.11, p. 320, after (11.46), for the coefficient bound and reconstruction on Schwartz tests (not read; unverified).
- For comparison on compactly supported tests only: S. Dyatlov, *Lecture notes for 18.155: distributions, elliptic regularity, and applications to PDEs*, Massachusetts Institute of Technology, 1 December 2026, §11.2.6, (11.55)–(11.57), pp. 134–135 (not read; unverified).
