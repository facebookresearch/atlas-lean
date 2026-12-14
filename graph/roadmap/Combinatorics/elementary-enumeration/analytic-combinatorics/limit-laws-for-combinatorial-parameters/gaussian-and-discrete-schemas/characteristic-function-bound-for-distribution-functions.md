# A characteristic-function bound for distribution functions

Write $F,G$ for the CDFs of two real laws and $f,g$ for their characteristic functions, using $f(t)=\int e^{itx}\,dF(x)$ and the same convention for $g$. Take $G$ differentiable with $\|G'\|_\infty<\infty$. For every $T>0$,

$$\|F-G\|_\infty\le \frac{1}{\pi}\int_{-T}^{T}\frac{|f(t)-g(t)|}{|t|}\,dt+\frac{24}{\pi T}\|G'\|_\infty.$$

The norms are suprema over the real line. The integral excludes the single point $t=0$ and is allowed to be infinite.

## Expansion

- Proof prerequisite: a form of [Fourier inversion for a difference of distribution functions](inversion-for-a-difference-of-distribution-functions.md) for laws that need not have a mean, such as the convolutions of $F$ and $G$ with [Pólya's distribution](polya-distribution.md), whose characteristic functions $f\omega_T$ and $g\omega_T$ are integrable. A page needs a source that settles it.

## Depends on

- [Characteristic function of a random variable](../../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/characteristic-function-random-variable.md)

## Proof depends on

- [Pólya's distribution](polya-distribution.md)
- [Smoothing by Pólya's distribution and the distance between distribution functions](smoothing-by-polya-distribution.md)

## Proof outline

Convolving $F$ and $G$ with Pólya's distribution $H_T$ multiplies their characteristic functions by $\omega_T$, which vanishes outside $[-T,T]$ and is at most $1$ in modulus. The inversion formula for the difference of the convolutions bounds its supremum by $\frac{1}{2\pi}\int_{-T}^{T}|f(t)-g(t)|\,|t|^{-1}\,dt$, and the smoothing lemma with $\lambda=\|G'\|_\infty$ gives the stated bound.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.4.2, Theorem IX.5, with the constants $c_1=1/\pi$ and $c_2=24/\pi$, p. 641; characteristic-function convention, p. 639](https://ac.cs.princeton.edu/home/AC.pdf).
- Rick Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019; author's version 5 of 11 January 2019, §3.4.4, proof of Theorem 3.4.17, the inequality before (3.4.1), p. 159.
  <https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf>
