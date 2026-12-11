# The absolutely continuous spectrum from the essential closure of finite positive boundary values

Let $\mu$ be a finite positive Borel measure on $\mathbb R$ and let $F(z)=\int_{\mathbb R}(t-z)^{-1}\,d\mu(t)$ for $\operatorname{Im}z>0$. Write $m$ for Lebesgue measure and $\mu_{\rm ac}$ for the absolutely continuous part of $\mu$ relative to $m$. Let

$$M_{\rm ac}=\left\{x\in\mathbb R:0<\limsup_{y\downarrow0}\operatorname{Im}F(x+iy)<+\infty\right\}.$$

The closed support $\sigma(\mu_{\rm ac})$ is the **essential closure** of $M_{\rm ac}$ with respect to $m$. Explicitly, $x\in\sigma(\mu_{\rm ac})$ if and only if for every $r>0$,

$$m\bigl((x-r,x+r)\cap M_{\rm ac}\bigr)>0.$$

The test requires positive length in every interval, not merely a point of $M_{\rm ac}$ there.

## Depends on

- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md): the Borel measure has finite mass.
- [Stieltjes transform of a probability measure](../../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md): the transform is formed from the entire measure, not just its absolutely continuous part.
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): essential closure is relative to ordinary length on the real line.
- [Lebesgue decomposition of a measure](../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/lebesgue-decomposition-of-a-measure.md): take the absolutely continuous summand in the decomposition with respect to length.
- [Essential range](../multiplication-operators-on-l/essential-range.md): the spectrum of the coordinate multiplier for this summand is its closed measure support.

## Proof depends on

- [Absolute continuity of a vector measure with respect to another](../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/absolute-continuity-of-measures/absolutely-continuous.md): $M_{\rm ac}$ carries $\mu_{\rm ac}$, so the mass of an interval equals the mass of its intersection with $M_{\rm ac}$. If that intersection has zero length, its mass vanishes by absolute continuity. The converse uses minimality: a measurable subset of $M_{\rm ac}$ of zero $\mu_{\rm ac}$-mass has zero length. Applying the two implications on each interval gives the essential closure.

## Expansion

Attach the boundary identification of the finite-positive-limsup set in (3.79) as a minimal support of the absolutely continuous part (Theorem 3.27, p. 126, and Appendix A, p. 338).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=128), second edition, AMS Graduate Studies in Mathematics 157, §3.2, (3.79), (3.82) and Lemma 3.14, (3.83), p. 116; the decomposition and coordinate multiplier spectra are (3.74)–(3.77), pp. 114–115. For the minimal-support input see §3.4, Theorem 3.27, p. 126, and Appendix A, p. 338.
