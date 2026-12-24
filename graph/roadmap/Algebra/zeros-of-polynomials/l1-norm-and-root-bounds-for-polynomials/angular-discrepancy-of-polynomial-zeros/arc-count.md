# An angular discrepancy bound for the roots of a polynomial

Let $P(z)=\prod_{j=1}^N(z-\alpha_j)$ be a monic complex polynomial of degree $N\ge 1$ with constant term $a_0\ne 0$. List the roots with multiplicity. For $s\ge 0$ put $\log^+s=\log(\max\{1,s\})$, and define

$$
h(P)=\frac{1}{2\pi}\int_0^{2\pi}\log^+\!\left(\frac{|P(e^{it})|}{\sqrt{|a_0|}}\right)\,dt.
$$

For an arc $I$ on the unit circle, let $|I|$ denote its length in radians, and let $N(I;P)$ count the indices $j$ for which $\alpha_j/|\alpha_j|\in I$. The angular discrepancy is the largest absolute difference between this count and the count proportional to the arc length. It satisfies

$$
\mathcal D(P)=\max_I\left|N(I;P)-\frac{N|I|}{2\pi}\right|\le\frac{8}{\pi}\sqrt{N\,h(P)}.
$$

## Depends on

- [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md), for counting the roots of a split polynomial with multiplicity; here the field is $\mathbb C$.
- [Argument of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/argument-of-a-complex-number.md), for the point on the unit circle specified by each nonzero root.
- [The positive logarithmic mean of a monic polynomial](positive-logarithmic-mean.md)
- [Angular discrepancy and arc counts of polynomial roots](discrepancy-of-root-directions.md)

## Proof depends on

- Soundararajan, Lemma 3 (v1, p. 5), credited there to an observation of Schur: replacing each root by its direction preserves the arc counts and does not increase $h$.
- [Jensen's formula](../../../../Analysis/complex-analysis/entire-functions/value-distribution-and-zeros/jensen-formula.md), including the case of zeros on the circle. For the projected polynomial, Lemma 4 and (7) in v1, pp. 6–7, relate its logarithm on the circle to the Fourier sums of its root directions. Proposition 5 (pp. 7–8) bounds the discrepancy tested against a smooth weight.
- [Fourier series](../../../../Analysis/harmonic-analysis/fourier-series/README.md), for the periodic convolution in Lemma 6 (v1, pp. 8–10). Soundararajan’s §5 (pp. 10–11) convolves an enlarged arc with a triangular kernel of integral one for normalized circle measure. Balancing the resulting smoothing and arc-length errors gives the upper bound; the complementary arc gives the other sign.
- [Projecting roots onto the circle does not increase the logarithmic mean](projection-to-root-directions.md)
- [A discrepancy estimate for continuous tests of root angles](continuous-tests-of-the-root-angles.md)
- [A weighted Fourier bound for a smoothed arc](../../../../Analysis/harmonic-analysis/fourier-series/fourier-coefficients/weighted-series-of-a-smoothed-arc.md)
- [A triangular convolution majorant for an arc](../../../../Analysis/harmonic-analysis/fourier-series/summability-kernels/triangular-majorant-for-an-arc.md)

## Expansion

Follow §5 of the author version, keeping both the normalization of the circle integral and the unnormalized root count when balancing the two errors.

## Sources

- K. Soundararajan, [*Equidistribution of Zeros of Polynomials*](https://doi.org/10.1080/00029890.2019.1546078), *American Mathematical Monthly* **126** (2019), no. 3. Locators refer to [arXiv:1802.06506v1](https://arxiv.org/pdf/1802.06506v1): §1, definitions pp. 1–3, Theorem 2 and (2) p. 3; proof §5, pp. 10–11. As recalled on p. 4, Erdős and Turán proved an earlier angular bound with a maximum-modulus height, Ganelius improved its constant, and Mignotte used the positive-logarithm average. The displayed bound with $8/\pi$ is Soundararajan’s.
