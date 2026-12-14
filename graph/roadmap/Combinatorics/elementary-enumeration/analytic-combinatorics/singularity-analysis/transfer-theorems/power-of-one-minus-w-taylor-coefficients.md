# Taylor coefficients of $(1-w)^{-s}$ in the exponent $s$

Let $L(w)=-\operatorname{Log}(1-w)$ and, for $s\in\mathbb C$ and $|w|<1$, let $(1-w)^{-s}=\exp(sL(w))$, the branch with value $1$ at $0$. For $n\ge0$ put $B_n(s)=\prod_{j=0}^{n-1}(s+j)/n!$, a polynomial of degree $n$ in $s$ with $B_0=1$. Then for every $s\in\mathbb C$

$$
(1-w)^{-s}=\sum_{n\ge0}B_n(s)\,w^n\qquad(|w|<1),
$$

so $[w^n](1-w)^{-s}=B_n(s)$. If $s\notin\{0,-1,-2,\ldots\}$, then $B_n(s)=\Gamma(n+s)/(\Gamma(s)\Gamma(n+1))$.

## Depends on

- [Algebraic and logarithmic model functions](algebraic-logarithmic-models.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Recurrence of the gamma function](../../../../../Analysis/special-functions/gamma-function/gamma-function-recurrence.md)
- Since $L'(w)=1/(1-w)$ and $\exp(L(w))=1/(1-w)$, the derivative of $\exp(sL(w))$ is $s\exp((s+1)L(w))$, that is $\frac{d}{dw}(1-w)^{-s}=s(1-w)^{-s-1}$ with the same convention. By induction the $n$th derivative is $s(s+1)\cdots(s+n-1)(1-w)^{-s-n}$, which is $n!\,B_n(s)$ at $w=0$.
- The function is holomorphic on the unit disc, so it is the sum of its Taylor series there, with the coefficients $B_n(s)$.
- For $s\notin\{0,-1,-2,\ldots\}$ the gamma recurrence gives $\Gamma(n+s)=s(s+1)\cdots(s+n-1)\Gamma(s)$, and $\Gamma(n+1)=n!$, where $\Gamma(s)\ne0$. Dividing gives the quotient.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.2, binomial coefficients and Eq. (11), p. 380](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
