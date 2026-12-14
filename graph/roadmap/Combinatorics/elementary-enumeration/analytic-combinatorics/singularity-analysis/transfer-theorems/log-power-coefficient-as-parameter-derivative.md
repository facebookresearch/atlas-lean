# Coefficients of integer logarithmic powers by parameter differentiation

Write $L(w)=-\operatorname{Log}(1-w)$ as in the standard model family. For $n\ge0$, let $B_n(s)=\prod_{j=0}^{n-1}(s+j)/n!$, where the empty product is $1$. For a complex exponent $a$ and integer $k\ge0$ one has the exact identity

$$
[w^n]\bigl((1-w)^{-a}L(w)^k\bigr)=B_n^{(k)}(a).
$$

The derivative is in the complex parameter $s$, not the series variable. For $s\notin\{0,-1,-2,\ldots\}$, $B_n(s)=\Gamma(n+s)/(\Gamma(s)\Gamma(n+1))$. At the excluded points differentiate the polynomial, not a pointwise totalisation of the gamma quotient. The model in this identity uses $L$ itself, not $L/w$.

## Depends on

- [Algebraic and logarithmic model functions](algebraic-logarithmic-models.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)

## Proof depends on

- [Taylor coefficients of $(1-w)^{-s}$ in the exponent $s$](power-of-one-minus-w-taylor-coefficients.md)
- [Differentiating a Cauchy coefficient integral in the exponent of $(1-w)^{-s}$](coefficient-integral-exponent-derivative.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- Fix $n$, $k$, $a$ and a radius $0<r<1$. The function $(1-w)^{-a}L(w)^k$ is holomorphic on the unit disc, so its coefficient of $w^n$ is $\frac1{2\pi i}\oint_{|w|=r}(1-w)^{-a}L(w)^k\,w^{-n-1}\,dw$. By the second page above, this integral is $I_n^{(k)}(a)$ for the function $I_n(s)=\frac1{2\pi i}\oint_{|w|=r}(1-w)^{-s}w^{-n-1}\,dw$.
- By the first page above, applied to the same coefficient formula, $I_n(s)=B_n(s)$ for every $s\in\mathbb C$. So $I_n$ and the polynomial $B_n$ are equal functions of $s$ and have the same $k$th derivative at $a$: $I_n^{(k)}(a)=B_n^{(k)}(a)$. This holds at every $a\in\mathbb C$, the poles of the gamma quotient included, because it is the derivative of the polynomial.
- The gamma quotient for $s\notin\{0,-1,-2,\ldots\}$ is the statement of the first page above.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.2, binomial coefficients and Eq. (11), p. 380](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Note VI.7, Eq. (28), p. 389](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
