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
- The function $L$ is continuous on the circle $|w|=r$, so $M=\max_{|w|=r}|L(w)|$ is finite. For $a\in\mathbb C$, $\exp(sL(w))=\exp(aL(w))\sum_{j\ge0}(s-a)^jL(w)^j/j!$, and on the circle the terms are bounded by $e^{|a|M}|s-a|^jM^j/j!$, which sum to a convergent series for every $s$, uniformly in $w$.
- Integrating term by term against $w^{-n-1}/(2\pi i)$, which the uniform convergence and the ML estimate justify, gives $I_n(s)=\sum_{j\ge0}c_j(a)(s-a)^j$ with $c_j(a)=\frac1{j!}\cdot\frac1{2\pi i}\oint_{|w|=r}L(w)^j(1-w)^{-a}w^{-n-1}\,dw$, a power series in $s-a$ with infinite radius of convergence.
- So $I_n$ is entire, and its $k$th derivative at $a$ is $k!\,c_k(a)$, the displayed integral at $s=a$. As $a$ is arbitrary, the formula holds for every $s$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Note VI.7, p. 389 (the operators of differentiation in $\alpha$ and coefficient extraction commute, "justified by Cauchy's coefficient formula upon differentiating under the integral sign")](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
