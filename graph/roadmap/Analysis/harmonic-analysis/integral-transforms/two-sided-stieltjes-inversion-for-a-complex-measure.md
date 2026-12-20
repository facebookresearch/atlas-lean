# Two-sided Stieltjes inversion for a complex measure

Let $\mu$ be a complex Borel measure of finite total variation on $\mathbb R$. For $z\notin\mathbb R$ put $F(z)=\int_{\mathbb R}(t-z)^{-1}\,d\mu(t)$. For each pair of finite real numbers $a<b$,

$$\lim_{y\downarrow0}\frac{1}{2\pi i}\int_a^b\bigl(F(x+iy)-F(x-iy)\bigr)\,dx=\mu((a,b))+\tfrac12\mu(\{a\})+\tfrac12\mu(\{b\}).$$

These interval limits determine $\mu$ uniquely. The operation on the left is a difference between the two half-plane values, not the imaginary part of the upper value. The endpoint terms carry the complex masses themselves, not their absolute values.

## Depends on

- [Integral pairing of a bounded measurable function and complex measure](../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral.md): at each nonreal argument the reciprocal kernel is a bounded measurable function of the real integration variable.
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the outer integral is over the real observation variable between the two fixed endpoints.

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): apply Fubini to the finite positive pieces of the real and imaginary parts. Subtracting the two kernels and dividing by $2\pi i$ gives $y/(\pi((t-x)^2+y^2))$; at each fixed $y>0$ it is bounded on a finite interval.
- [Arctangent integral](../../complex-analysis/cauchy-theory/contour-integrals-over-rectangles/integral-div-add-sq.md): the integrated kernel is $\pi^{-1}(\arctan((b-t)/y)-\arctan((a-t)/y))$. It stays between zero and one and tends to one inside, one half at either endpoint, and zero outside.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): use the finite total variation for domination, or pass to the limit against each of the four positive pieces separately.
- [Rectangle uniqueness for measures on $\mathbb{R}^d$](../../../MeasureTheory/measures/uniqueness-of-measures-on-euclidean-space/eq-of-forall-ioc-eq.md): for uniqueness compare two measures at endpoints outside the countable set of atoms of their total variations. Approximation by such endpoints recovers the mass of every half-open interval $(a,b]$. For the real and imaginary parts of the difference separately, the positive and negative Jordan parts therefore agree on these intervals and hence everywhere.

## Related topics

- [Stieltjes inversion formula](../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-perron-inversion-and-weak-convergence.md): for a positive measure and atom-free endpoints one may equivalently use the upper imaginary part.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=140), AMS Graduate Studies in Mathematics 157 (2014), §3.4: the inversion and uniqueness statement for complex measures is posed as an exercise in Problem 3.29, printed p. 128, and is proved on this page. The positive-measure kernel computation is Theorem 3.23, (3.104), pp. 123–124. The next problem on p. 128 asks for a concrete complex transform; it is not a proof of the inversion formula.
