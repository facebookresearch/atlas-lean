# Generating-function bounds for discrete distribution functions

Take two laws on $\mathbb Z_{\ge0}$ with CDFs $F,G$ and PGFs $p,q$. Write $d=\sup_{k\ge0}|F(k)-G(k)|$.

If the laws have finite first moments, then for $0<T<\pi$,

$$d\le\frac14\int_{-T}^{T}\frac{|p(e^{it})-q(e^{it})|}{|t|}\,dt+\frac{\pi}{2T}\sup_{T\le|t|\le\pi}|p(e^{it})-q(e^{it})|.$$

The integral omits $t=0$. Under the alternative assumption that both PGFs are holomorphic on $|u|<R$ with $R>1$, every $1<r<R$ gives

$$d\le\frac{\sup_{|u|=r}|p(u)-q(u)|}{r-1}.$$

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)

## Proof depends on

- [Series form of the probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf-eq-tsum.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Fourier coefficients of the discrete-time Fourier transform](../../../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/fourier-coeff-dtft.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)

## Sources

The outer-arc factor follows from the proof of Eq. (11) on p. 625; it differs from the factor printed in that equation.

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.2.2, Theorem IX.2(i)–(ii), Eqs. (11)–(13) and proof, p. 625](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [book errata](https://ac.cs.princeton.edu/errata), p. 625, Eq. (11), corrected outer-arc constant.
