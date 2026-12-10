# The Fourier Sobolev space $H^s(\mathbb R^n)$

Fix $s\in\mathbb R$. The space $H^s(\mathbb R^n)$ consists of the continuous complex-linear functionals $u$ on $\mathcal S(\mathbb R^n)$ for which there is a measurable $g:\mathbb R^n\to\mathbb C$ satisfying both conditions below.

$$
\int_{\mathbb R^n}(1+|\xi|^2)^s |g(\xi)|^2\,d\xi < \infty.
$$

The second condition is that, for every $\varphi\in\mathcal S(\mathbb R^n)$,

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
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, chapter 11](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf), World Scientific, 2001, §11.8, Definition 11.38, p. 313; §11.2, pp. 291–292, (11.7), and §11.6, Definition 11.30, (11.31)–(11.32), p. 306, for the distribution pairing.

## Related topics

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Homogeneous Sobolev seminorm for the Hölder embedding](../sobolev-embedding-theorem/dot-hseminorm.md)
