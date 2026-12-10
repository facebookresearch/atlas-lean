# Angular-frequency Fourier transform in square mean

For $n\ge1$, take complex $L^2(\mathbb R^n)$ with Lebesgue measure. In the symmetric angular-frequency convention, the Fourier transform $\widehat f$ of $f$ is specified by the $L^2$ limit, in the variable $\xi$, of the functions

$$
\xi\longmapsto (2\pi)^{-n/2}\int_{|x|\le m} f(x)e^{-i x\cdot\xi}\,dx,
\qquad m=1,2,\ldots .
$$

The limit here is taken in norm, not pointwise.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../function-spaces/sobolev-embedding-theorem/e.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Fourier integral at an inverse continuous character](../continuous-character-fourier-integrals/fourier-integral.md)

## Proof depends on

- [Plancherel inner-product identity on $L^2$](../time-frequency-representations/plancherel-inner-product-identity.md)

## Expansion

Attach the agreement of the extended transform with the Fourier integral on $L^1\cap L^2$ and the ball truncation argument in Lemma 7.6 and (7.12), §7.1, p. 190.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=202), 2nd ed., AMS Graduate Studies in Mathematics 157, §7.1, p. 187, (7.3), and p. 190, Theorem 7.5, Lemma 7.6 and the cutoff formula (7.12).
