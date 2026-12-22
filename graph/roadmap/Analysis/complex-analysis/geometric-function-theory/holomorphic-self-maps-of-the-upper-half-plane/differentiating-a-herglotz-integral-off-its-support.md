# Differentiating a Herglotz integral off its support

Let $a\in\mathbb R$, $b\ge0$, and let $\mu$ be a positive Borel measure on $\mathbb R$ with $\int_{\mathbb R}(1+t^2)^{-1}\,d\mu(t)<\infty$. Write $S$ for its closed support: a point is in $S$ if every open interval about it has positive measure. Form the compensated integral

$$F(z)=a+bz+\int_{\mathbb R}\left(\frac{1}{t-z}-\frac{t}{1+t^2}\right)d\mu(t).$$

On $\mathbb C\setminus S$ this expression is holomorphic, with complex derivative

$$F'(z)=b+\int_{\mathbb R}\frac{d\mu(t)}{(t-z)^2}.$$

The formula applies at real points outside $S$ as well as at nonreal points. The denominator is a complex square, not the squared absolute value.

## Depends on

- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md): the measure is nonnegative, but need not have finite total mass.
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md): use the Borel sets on the real line.
- [Holomorphic function](../../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md): holomorphy is on the open complement of the real support, viewed in the complex plane.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): integrate the combined complex kernel, not the two terms independently.

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): fix a closed disk disjoint from $S$. For $z$ in this disk and $t\in S$, each of $(1+tz)/(t-z)$ and $(1+t^2)/(t-z)^2$ is bounded uniformly: on bounded $t$ use separation from the disk, and for large $|t|$ use $|t-z|\ge |t|/2$. The compensated integrand and its derivative are therefore dominated by constants times $(1+t^2)^{-1}$, which is integrable by hypothesis. The derivative of $1/(t-z)$ in $z$ has positive sign.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=133), AMS Graduate Studies in Mathematics 157 (2014), §3.4, Theorem 3.20, converse after (3.94)–(3.95) and the derivative identity (3.97), p. 121; proof, p. 122, estimate preceding the worked examples.
- Pinned mathlib4, [`MeasureTheory.hasDerivAt_resolventTransform`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/ResolventTransform.lean#L134-L136): a finite-measure, uncompensated counterpart. [`Measure.mem_support_iff_forall`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Support.lean#L70-L76) identifies the support by its neighborhoods; [`Measure.measure_compl_support`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Support.lean#L194-L202) gives its null complement on the real line. Neither support fact asserts the displayed derivative.
