# Wiener’s continuous-time mean-square formula on the real line

Let $\mu$ be a finite complex Borel measure on $\mathbb R$. Use the Fourier transform

$$\widehat\mu(t)=\int_{\mathbb R}e^{-itx}\,d\mu(x),\qquad t\in\mathbb R.$$

Then

$$\lim_{T\to+\infty}\frac1T\int_0^T |\widehat\mu(t)|^2\,dt
=\sum_{x\in\mathbb R}|\mu(\{x\})|^2.$$

The sum has finite value, not necessarily finitely many nonzero terms. Each term uses the modulus of the complex mass of a single point. No positivity or probability normalization is assumed.

## Depends on

- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md): the measure is defined on the Borel sets of the real line, including singletons.
- [Integral pairing of a bounded measurable function and complex measure](../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral.md): the complex exponential in the transform is a bounded measurable integrand of modulus one.
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): time is integrated against ordinary Lebesgue measure over the interval from zero to the positive endpoint $T$.

## Proof depends on

- [Complex Integral conjugate Complex Measure](../../../MeasureTheory/signed-vector-measures/complex-measures/complex-integral-conjugate-complex-measu.md): the conjugate of the Fourier integral is the integral of $e^{ity}$ against $\bar\mu$, where $\bar\mu(E)=\overline{\mu(E)}$. Multiplying the two integrals gives the kernel $e^{-it(x-y)}$.
- [Jordan decomposition of a finite signed measure](../../../MeasureTheory/signed-vector-measures/jordan-decomposition-of-signed-measures/to-signed-measure-to-jordan-decomposition.md): split the real and imaginary signed parts into differences of finite positive measures to apply the positive-measure versions of Fubini and dominated convergence term by term.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): the integrand is bounded and the time interval and measure factors have finite measure. Interchanging integrals gives the kernel $K_T(s)=T^{-1}\int_0^T e^{-its}\,dt$ with $s=x-y$.
- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): $K_T(0)=1$. For $s\ne0$ an antiderivative yields $K_T(s)=(1-e^{-iTs})/(iTs)\to0$. For all $s$, $|K_T(s)|\le1$ since it averages functions of modulus one.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): under the finite positive component measures the constant bound one is integrable. The limiting kernel is the indicator of the diagonal $x=y$.
- [Finite total variation of a complex measure](../../../MeasureTheory/signed-vector-measures/regular-total-variation-of-vector-signed-and-com/is-finite-measure-variation-2.md): only countably many $y$ can have a nonzero singleton mass: for every positive integer $n$, only finitely many disjoint singletons can have $|\mu(\{y\})|\ge 1/n$, by finite total variation.
- [Complex integral of a scalar measurable indicator](../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-indicator-const.md): integrating the diagonal indicator in $x$ gives $\mu(\{y\})$. Integrate this countably supported function in $y$ by finite truncation and dominated convergence: the contribution at $y$ is $\mu(\{y\})\bar\mu(\{y\})=|\mu(\{y\})|^2$. The truncations are bounded in modulus by the total variation of $\mu$.

## Related topics

- [Wiener's atom-detection formula](../fourier-series/fourier-coefficients/fourier-coefficients-of-measures-on-the-circle/wiener-atom-detection.md): on the circle the measure is a probability measure and frequencies are integers averaged by a finite sum. Here the measure is complex on the line and the average is an integral over real time.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=162), second edition, AMS Graduate Studies in Mathematics 157, §5.2, Theorem 5.5 (Wiener), (5.13)–(5.14) and proof, printed pp. 150–151.
- Pinned Mathlib: [decomposition into two signed measures](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Complex.lean#L86-L93), [countability of disjoint positive-mass sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Typeclasses/SFinite.lean#L300-L303), and [integrating a complex exponential on a real interval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean#L242-L250).
