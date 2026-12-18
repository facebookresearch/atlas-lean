# Fourier series of the Dirac comb on the line

Let $\delta_a$ denote evaluation at $a$ on complex Schwartz tests on $\mathbb R$. These are smooth functions $\varphi$ for which $\sup_x |x^j\varphi^{(k)}(x)|$ is finite for all nonnegative integers $j,k$. In the continuous complex-linear dual of the Schwartz space, the comb with spacing $2\pi$ satisfies

$$
\sum_{m\in\mathbb Z}\delta_{2\pi m}=\frac{1}{2\pi}\sum_{n\in\mathbb Z}e^{inx}.
$$

Both series converge after evaluation on each Schwartz test. On the right the term $e^{inx}$ pairs with $\varphi$ by $\int_{\mathbb R}e^{inx}\varphi(x)\,dx$, with Lebesgue measure and no conjugation.

## Depends on

- [Delta distribution](../tempered-distributions/definitions-and-examples/delta-distribution.md)
- [Regular tempered distributions of polynomially weighted integrable functions](../tempered-distributions/definitions-and-examples/regular-tempered-distribution.md)
- [Tempered distribution](../tempered-distributions/definitions-and-examples/tempered-distribution.md)
- [Schwartz functions and their seminorm topology](../tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Continuous dual of a topological module](../../../Topology/topological-modules/dual-space.md)
- [Weak-star topology on the continuous dual](../../../Topology/topological-modules/weak-star-topology.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Poisson summation formula for functions with power decay](../../harmonic-analysis/fourier-series/poisson-summation-formula.md): apply the unit-period scalar identity at zero to $f(t)=\varphi(2\pi t)$. Its samples give the comb, while its $n$th sampled transform is $(2\pi)^{-1}\int_{\mathbb R}e^{-inx}\varphi(x)\,dx$. Reindex $n$ by $-n$.
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md): the test and its transform are rapidly decreasing, so both sampled scalar series converge absolutely.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 11](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=34), §11.11, Theorem 11.45 and (11.41)–(11.44) on p. 319, followed by the identity (11.46) and the paragraph interpreting its coefficients on p. 320; §11.4, (11.11), p. 298, for convergence on tests.
- Semyon Dyatlov, [*Lecture notes for 18.155: distributions, elliptic regularity, and applications to PDEs*](https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=133), 1 December 2026, §11.2.6, Theorem 11.32, (11.53)–(11.54), p. 133; the coefficients of the periodic point mass are also given on p. 135.
- [Poisson summation on Schwartz functions in pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/PoissonSummation.lean#L215), in the unit-lattice, cycle-frequency convention.

## Related topics

- [The Dirac comb is a tempered distribution](../dirac-comb-to-tempered-distribution.md): the unit-lattice evaluation functional is tempered; this page identifies an exponential series for the comb with spacing $2\pi$.
