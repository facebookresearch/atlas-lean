# Polynomial Fourier symbols of differential operators on tempered distributions

Let $T\in\mathcal S'(\mathbb R^n)$ and let $p(\xi)=\sum_\alpha c_\alpha\xi^\alpha$ be a complex polynomial. With $\mathcal F$ the angular Fourier transform, one has an equality of tempered distributions

$$
 \mathcal F\bigl(p(-i\partial)T\bigr)=p\,\mathcal FT.
$$

The left operator is $\sum_\alpha c_\alpha(-i)^{|\alpha|}\partial^\alpha$, where $|\alpha|=\sum_j\alpha_j$ and $\langle\partial^\alpha T,\varphi\rangle=(-1)^{|\alpha|}\langle T,\partial^\alpha\varphi\rangle$ on Schwartz tests. On the right, $\langle p\,\mathcal FT,\varphi\rangle=\langle\mathcal FT,p\varphi\rangle$. No coefficient of $p$ is conjugated.

## Depends on

- [Angular Fourier transforms on tempered distributions](angular-fourier-transforms-on-tempered-distributions.md)
- [Multi-index monomial](../../harmonic-analysis/integral-transforms/hausdorff-moment-problem/monomial-2.md)
- [Mixed Partial](../spaces-of-test-functions/mixed-partial.md)

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md): differentiating the exponential in frequency produces a spatial coordinate.
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): the required polynomial multiples of a Schwartz test are integrable and dominate the differentiated kernel.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part I](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=757), UC San Diego lecture notes, June 9, 2003, §34.5, Lemma 34.53 and proof, p. 747; Definition 34.45, p. 743; §34.2, Definition 34.8, p. 728 (distributional differentiation); §32.1, Theorem 32.3(6), (32.4), p. 684.
