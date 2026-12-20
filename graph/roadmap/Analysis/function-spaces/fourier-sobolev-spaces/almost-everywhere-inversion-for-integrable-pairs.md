# Almost-everywhere inversion when a function and its transform are integrable

Let $n$ be a positive integer. Let $f$ belong to [$L^1(\mathbb R^n)$](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), with complex values. For $p\in\mathbb R^n$, let $\widehat f(p)$ denote the Fourier transform defined by the [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

$$
\widehat f(p)=\frac{1}{(2\pi)^{n/2}}\int_{\mathbb R^n}e^{-ip\cdot x}f(x)\,dx,
$$

with $p\cdot x$ the Euclidean inner product and $dx$ Lebesgue measure. Suppose $\widehat f$ also belongs to $L^1(\mathbb R^n)$. For $x\in\mathbb R^n$, let $\check{\widehat f}(x)$ denote the inverse Fourier integral

$$
\check{\widehat f}(x)=\frac{1}{(2\pi)^{n/2}}\int_{\mathbb R^n}e^{ix\cdot\xi}\widehat f(\xi)\,d\xi,
$$

with $\xi\in\mathbb R^n$ and $d\xi$ Lebesgue measure. Then $\check{\widehat f}$ agrees with $f$ [almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md) with respect to Lebesgue measure.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Fourier integral at an inverse continuous character](../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

None.

## Expansion

- Prove that $\mathcal F(e^{-z|x|^2/2})(p)=z^{-n/2}e^{-|p|^2/(2z)}$ for $\operatorname{Re}z>0$ (Teschl, 2014, §7.1, Lemma 7.3, (7.8), p. 188).
- Prove that for $f\in L^1(\mathbb R^n)$, $\int_{\mathbb R^n}(2\pi)^{-n/2}e^{-|z|^2/2}f(x+\sqrt\varepsilon z)\,dz\to f(x)$ as $\varepsilon\downarrow0$ for almost every $x$ (used without proof in Teschl, 2014, §7.1, paragraph after Lemma 7.7, p. 191).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS, Graduate Studies in Mathematics 157, §7.1, paragraph after Lemma 7.7, p.191; Theorem 7.4, p.189.

## Related topics

- [Riemann–Lebesgue lemma on $\mathbb R^n$](riemann-lebesgue-on-euclidean-space.md)
- [Classical derivatives from integrable Fourier moments](classical-derivatives-from-integrable-fourier-moments.md)
