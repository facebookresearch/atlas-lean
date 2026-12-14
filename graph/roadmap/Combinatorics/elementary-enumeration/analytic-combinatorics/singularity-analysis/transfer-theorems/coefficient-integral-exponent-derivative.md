# Differentiating a Cauchy coefficient integral in the exponent of $(1-w)^{-s}$

Let $L(w)=-\operatorname{Log}(1-w)$, fix $n\ge0$ and $0<r<1$, and for $s\in\mathbb C$ put $(1-w)^{-s}=\exp(sL(w))$ and

$$
I_n(s)=\frac1{2\pi i}\oint_{|w|=r}(1-w)^{-s}\,w^{-n-1}\,dw.
$$

Then $I_n$ is an entire function of $s$, and for every integer $k\ge0$ and every $s\in\mathbb C$

$$
I_n^{(k)}(s)=\frac1{2\pi i}\oint_{|w|=r}L(w)^k\,(1-w)^{-s}\,w^{-n-1}\,dw.
$$

The derivative on the left is in the complex parameter $s$: differentiation in $s$ and coefficient extraction commute.

## Depends on

- [Algebraic and logarithmic model functions](algebraic-logarithmic-models.md)

## Proof depends on

- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Note VI.7, p. 389 (the operators of differentiation in $\alpha$ and coefficient extraction commute, "justified by Cauchy's coefficient formula upon differentiating under the integral sign")](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
