# An angular discrepancy bound for the roots of a polynomial

Let $P(z)=\prod_{j=1}^N(z-\alpha_j)$ be monic of degree $N\ge1$ with $a_0=P(0)\ne0$. Count roots with multiplicity. For each circular arc $I$, let $N(I;P)$ count the indices $j$ with $\alpha_j/|\alpha_j|\in I$ and let $|I|$ be the length in radians. Write

$$
h(P)=\frac1{2\pi}\int_0^{2\pi}\log^+\!\left(\frac{|P(e^{it})|}{\sqrt{|a_0|}}\right)\,dt,
\qquad \log^+s=\log(\max\{1,s\})\quad(s\ge0).
$$

The angular discrepancy satisfies

$$
\mathcal D(P)=\max_I\left|N(I;P)-\frac{N|I|}{2\pi}\right|\le\frac8\pi\sqrt{N h(P)}.
$$

## Depends on

- [The positive logarithmic mean of a monic polynomial](positive-logarithmic-mean.md)
- [Angular discrepancy and arc counts of polynomial roots](discrepancy-of-root-directions.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Projecting roots onto the circle does not increase the logarithmic mean](projection-to-root-directions.md)
- [A discrepancy estimate for continuous tests of root angles](continuous-tests-of-the-root-angles.md)
- [A weighted Fourier bound for a smoothed arc](../../../../Analysis/harmonic-analysis/fourier-series/fourier-coefficients/weighted-series-of-a-smoothed-arc.md)
- [A triangular convolution majorant for an arc](../../../../Analysis/harmonic-analysis/fourier-series/summability-kernels/triangular-majorant-for-an-arc.md)
- Summability of the inverse squares of positive integers, and the complementary-arc identity for counts and lengths.

## Expansion

Reduce to roots on the circle. Apply the continuous test estimate to the triangular majorant and separate the error from the widened length. Balance the two bounds for $0<\delta<\pi$. Handle zero height by a limit and a proposed width at least $\pi$ by the trivial discrepancy bound. Use complementary arcs with complementary endpoint membership for the opposite sign. Check attainment of the maximum using the finitely many root directions.

## Sources

- K. Soundararajan, [*Equidistribution of Zeros of Polynomials*](https://arxiv.org/pdf/1802.06506v1), §1, pp. 1–3, Theorem 2 and (2), p. 3, and §5, (8)–(9) and proof, pp. 10–11. The [arXiv listing](https://arxiv.org/abs/1802.06506v1) states the paper was to appear in the *American Mathematical Monthly* (arXiv:1802.06506v1, listing read 19 December 2026).
- On p. 4 Soundararajan credits Erdős and Turán with an earlier bound in terms of maximum modulus, Ganelius with a better constant and Mignotte with using the positive logarithmic mean. The constant $8/\pi$ here is Soundararajan’s.
- K. Soundararajan, [*Equidistribution of Zeros of Polynomials*](https://doi.org/10.1080/00029890.2019.1546078), *American Mathematical Monthly* **126** (2019), no. 3 (not read; unverified).
