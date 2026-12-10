# A characteristic-function bound for distribution functions

Write $F,G$ for the CDFs of two real laws and $f,g$ for their characteristic functions, using $f(t)=\int e^{itx}\,dF(x)$ and the same convention for $g$. Take $G$ differentiable with $\|G'\|_\infty<\infty$. For every $T>0$,

$$\|F-G\|_\infty\le \frac{1}{\pi}\int_{-T}^{T}\frac{|f(t)-g(t)|}{|t|}\,dt+\frac{24}{\pi T}\|G'\|_\infty.$$

The norms are suprema over the real line. The integral excludes the single point $t=0$ and is allowed to be infinite.

## Expansion

Missing: the Fourier cutoff and de-smoothing estimates for the constants cited in Theorem IX.5, p. 641.

## Depends on

- [Characteristic function of a random variable](../../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/characteristic-function-random-variable.md)

## Proof depends on

- [Fourier Inv eq integral](../../../../../Analysis/harmonic-analysis/fourier-transform/restriction-and-smoothing/fourier-inv-eq-integral.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.4.2, Theorem IX.5 and its proof, including the constants from Feller [206, vol. II, p. 538], p. 641; §IX.4.2, characteristic-function convention, p. 639](https://ac.cs.princeton.edu/home/AC.pdf).
