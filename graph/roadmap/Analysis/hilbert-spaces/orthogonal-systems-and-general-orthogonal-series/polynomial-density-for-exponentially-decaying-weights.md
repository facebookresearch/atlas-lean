# Orthogonal polynomials are complete for an exponentially decaying line weight

Let $w:\mathbb R\to[0,\infty)$ be measurable, positive on a set of positive Lebesgue measure, and satisfy $w(x)\le C e^{-k|x|}$ almost everywhere for some $C,k>0$. Orthogonalize the monomials $1,x,x^2,\ldots$ in $L^2(\mathbb R,w(x)\,dx)$ and normalize the resulting polynomials. They form a complete orthonormal system: their finite complex linear combinations are dense in the complex weighted $L^2$ norm. No compactness of the support is assumed.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): use the measure $w(x)\,dx$; values on its null sets do not distinguish vectors.

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../inner-product-spaces-and-their-completions/cauchy-schwarz.md): all monomials are square integrable by exponential decay, and no nonzero polynomial has zero norm, since it has only finitely many real roots. Subtracting the projections onto earlier normalized polynomials leaves a nonzero leading coefficient at each degree, so every initial polynomial span is unchanged. If $f$ is orthogonal to the polynomials, write $h=\overline f w$. For $0<d<k/2$, $\int|h|e^{d|x|}\,dx\le\|f\|_{L^2(w)}(\int w e^{2d|x|}\,dx)^{1/2}<\infty$, and $\int x^j h(x)\,dx=0$ for every $j\ge0$.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): put $F(z)=\int e^{-izx}h(x)\,dx$. Around every real center $t$ the power series for $e^{-i(z-t)x}$ integrates term by term for $|z-t|<d$, since its absolute sum is bounded by $e^{d|x|}$. At $t=0$ all coefficients vanish by the moment identities, so $F$ vanishes in that disc. At the centers $\pm d/2$, and successively every integer multiple of $d/2$, it already vanishes in a neighborhood, hence all Taylor coefficients there are zero. The resulting overlapping discs give $F=0$ on the whole real axis.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): for any smooth compactly supported $\varphi$, its Fourier transform is integrable (twice integrating by parts gives quadratic decay). By Fourier inversion and Fubini, $\int h\varphi=\int\widehat\varphi(t)F(-2\pi t)\,dt=0$ in the cycles-per-unit convention; the absolute product integral is at most $\|h\|_1\|\widehat\varphi\|_1$.
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md): the inversion just used applies to the continuous integrable test with integrable transform; it is not assumed for an arbitrary weighted-space vector.
- [Smooth compactly supported functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): approximate the conjugate phase of $h$ in $L^1(|h|\,dx)$ by compact smooth tests, applying density to the real and imaginary parts. The pairing gives $\int |h|=0$, hence $f=0$ almost everywhere for $w\,dx$.
- [Existence and uniqueness of the nearest point](../hilbert-projection-theorem/exists-unique-nearest-point-of-complete.md): if the closed complex polynomial span were proper, take the nearest point to a vector outside it in the underlying real Hilbert space. Testing the residual against a span vector and its multiple by $i$ gives a nonzero complex-orthogonal vector, contrary to the preceding argument.

## Related topics

- [Hilbert basis of orthogonal polynomials on $[-1, 1]$](../orthogonal-polynomial-hilbert-basis.md): the Legendre basis on a bounded interval with constant weight.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=277), AMS Graduate Studies in Mathematics 157 (2014), §10.3. Completeness for this weight is posed as an exercise in Problem 10.5, p. 265, with the orthogonalization in Problem 10.4, p. 264. The hint uses the strip extension in Problem 7.8 and Fourier differentiation in Problem 7.3, p. 194. The argument above verifies the required continuation and uniqueness.
