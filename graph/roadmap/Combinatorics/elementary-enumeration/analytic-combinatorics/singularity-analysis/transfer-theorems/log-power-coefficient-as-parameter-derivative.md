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

- [Binomial series of $1/(1-x)^a$ on the unit disc](../../../../../Analysis/sequences-and-series/power-series/binomial-series-of-one-over-a-complex-power.md)
- [Differentiating a Cauchy coefficient integral in the exponent of $(1-w)^{-s}$](coefficient-integral-exponent-derivative.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Recurrence of the gamma function](../../../../../Analysis/special-functions/gamma-function/gamma-function-recurrence.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.2, binomial coefficients and Eq. (11), p. 380](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Note VI.7, Eq. (28), p. 389](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
