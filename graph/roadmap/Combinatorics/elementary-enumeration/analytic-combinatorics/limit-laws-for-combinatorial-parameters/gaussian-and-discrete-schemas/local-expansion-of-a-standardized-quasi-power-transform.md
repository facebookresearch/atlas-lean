# Local expansion of a standardized quasi-power transform

Let $X_n$ be real random variables with moment generating functions $M_n(s)=\mathbb E e^{sX_n}$ finite on a common real interval $(-r,r)$, $r>0$, with holomorphic extensions to $|s|<r$. Let $U,V$ be holomorphic on $|s|\le r$, let $\beta_n,\kappa_n\to+\infty$, and suppose, uniformly in $|s|<r$,

$$M_n(s)=\exp(\beta_nU(s)+V(s))\bigl(1+O(\kappa_n^{-1})\bigr),$$

with $U''(0)>0$. Let $M^*_n(s)=\mathbb E e^{sX^*_n}$ be the moment generating function of the standardized variable $X^*_n=(X_n-\beta_nU'(0))/\sqrt{\beta_nU''(0)}$, so that

$$\log M^*_n(s)=-\frac{\beta_nU'(0)}{\sqrt{\beta_nU''(0)}}\,s+\log M_n\Bigl(\frac{s}{\sqrt{\beta_nU''(0)}}\Bigr).$$

Then there is $c>0$ such that, as $n\to\infty$, the logarithm of $M^*_n$ that vanishes at $0$ satisfies

$$\log M^*_n(s)=\frac{s^2}{2}+O\Bigl(\frac{|s|+|s|^3}{\beta_n^{1/2}}\Bigr)+O\Bigl(\frac{1}{\kappa_n}\Bigr),$$

uniformly for $|s|\le c\beta_n^{1/2}$.

## Depends on

None.

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)

## Proof outline

With $\sigma=s/\sqrt{\beta_nU''(0)}$, the logarithm of $M_n(\sigma)$ is $\beta_nU(\sigma)+V(\sigma)+O(\kappa_n^{-1})$. Expanding $U$ and $V$ to third order at $\sigma=0$, and using $M^*_n(0)=1$, gives the expansion.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.5, Lemma IX.1, the assumption (31), the standardized transform and Eq. (33) in its proof, pp. 646–647](https://ac.cs.princeton.edu/home/AC.pdf).
