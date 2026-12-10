# The Fourier Sobolev space $H^s(\mathbb R^n)$

Fix a real order $s$. Let $u$ be a continuous complex-linear functional on the Schwartz space $\mathcal S(\mathbb R^n)$. Then $u$ belongs to $H^s(\mathbb R^n)$ when its Fourier transform is represented by a function $g$ with the following weighted square integral finite:

$$
\int_{\mathbb R^n}(1+|\xi|^2)^s |g(\xi)|^2\,d\xi < \infty.
$$

Here representation means that for every Schwartz test function $\varphi$,

$$
u(\widehat\varphi)=\int_{\mathbb R^n}g(\xi)\varphi(\xi)\,d\xi,
\qquad
\widehat\varphi(x)=(2\pi)^{-n/2}\int_{\mathbb R^n}e^{-ix\cdot\xi}\varphi(\xi)\,d\xi.
$$

## Depends on

- [Euclidean space $\mathbb{R}^n$](../sobolev-embedding-theorem/e.md)
- [Schwartz space](../../distributions/schwartz-space/README.md)
- [Continuous dual of a topological module](../../../Topology/topological-modules/dual-space.md)
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Expansion

Attach the regular tempered distribution and distributional Fourier transform of Hunter–Nachtergaele, §11.2, Example 11.6, p. 292, and §11.6, Definition 11.30, p. 306.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, chapter 11](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf), World Scientific, 2001, §11.8, Definition 11.38, p. 313; §11.2, pp. 291–292, (11.7), and §11.6, Definition 11.30, (11.31)–(11.32), p. 306, for the distribution pairing.

## Related topics

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Homogeneous Sobolev seminorm for the Hölder embedding](../sobolev-embedding-theorem/dot-hseminorm.md)
