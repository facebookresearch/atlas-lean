# Coefficients of integer logarithmic powers by parameter differentiation

Write $L(w)=-\operatorname{Log}(1-w)$ as in the standard model family. For $n\ge0$, let $B_n(s)=\prod_{j=0}^{n-1}(s+j)/n!$, where the empty product is $1$. For a complex exponent $a$ and integer $k\ge0$ one has the exact identity

$$
[w^n]\bigl((1-w)^{-a}L(w)^k\bigr)=B_n^{(k)}(a).
$$

The derivative is in the complex parameter $s$, not the series variable. For $s\notin\{0,-1,-2,\ldots\}$, $B_n(s)=\Gamma(n+s)/(\Gamma(s)\Gamma(n+1))$. At the excluded points differentiate the polynomial, not a pointwise totalisation of the gamma quotient. The model in this identity uses $L$ itself, not $L/w$.



## Expansion

Use the exact complex binomial Taylor series to identify the undifferentiated coefficient with the shifted falling product, hence with $B_n(s)$. On any fixed coefficient circle $|w|=r<1$, the series for $\exp((s-a)L(w))$ converges uniformly in $w$ for $s$ in a closed disc about $a$ because $L$ is bounded on the circle. Integrating this series term by term in the coefficient formula identifies the $k$th parameter derivative with coefficient extraction after multiplication by $L^k$.

## Depends on

- [Algebraic and logarithmic model functions](algebraic-logarithmic-models.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Recurrence of the gamma function](../../../../../Analysis/special-functions/gamma-function/gamma-function-recurrence.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.2, binomial coefficients and Eq. (11), p. 380](https://ac.cs.princeton.edu/home/AC.pdf); [Note VI.7, Eq. (28), p. 389](https://ac.cs.princeton.edu/home/AC.pdf).
