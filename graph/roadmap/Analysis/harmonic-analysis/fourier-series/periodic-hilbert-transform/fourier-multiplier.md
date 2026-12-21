# Fourier multiplier of the periodic Hilbert transform

Let $f$ belong to complex $L^2(\mathbb T)$ on the circle $\mathbb T=\mathbb R/(2\pi\mathbb Z)$. Write its Fourier series in the form $f(x)=\sum_{n\in\mathbb Z} c_n e^{inx}$ in $L^2$. The periodic Hilbert transform $Hf$ is defined by the Fourier series

$$
(Hf)(x)=\sum_{n\in\mathbb Z} m_n c_n e^{inx},\qquad
m_n=\begin{cases}
 i & n>0,\\
 0 & n=0,\\
 -i & n<0.
\end{cases}
$$

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Fourier series of a square-integrable function converge in L²](../convergence-of-fourier-series/fourier-series-converges-in-l2.md): at period $2\pi$ the characters are $e^{inx}$, and the series with the Fourier coefficients of $f$ represents $f$ in $L^2$, not necessarily pointwise.
- [Bounded diagonal operator on a Hilbert basis](../../../operator-theory/integral-and-multiplication/diagonal-operators/diagonal-operator.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis* (World Scientific, 2001), §8.4, [Example 8.32, p. 200](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=14), the Fourier-series definition in the periodic example.

## Related topics

- [Hilbert transform and Gabor analytic signal](../../../../InformationTheory/signal-processing/neural-time-frequency-and-spectral-analysis/hilbert-transform-and-analytic-signal.md)
