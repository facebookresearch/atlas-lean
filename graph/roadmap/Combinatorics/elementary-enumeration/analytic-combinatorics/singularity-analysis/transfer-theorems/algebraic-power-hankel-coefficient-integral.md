# Rescaled Hankel integral for the coefficients of an algebraic power

Fix $a\in\mathbb C\setminus\{0,-1,-2,\ldots\}$ and use the branch $(1-w)^{-a}=M_{a,0}(w)$ normalised at $0$. Let $\mathcal H$ be the oriented path that starts at $+\infty-i$, runs along the line $\operatorname{Im}t=-1$ to $-i$, follows the left half of the unit circle through $-1$ to $i$, and runs along the line $\operatorname{Im}t=1$ towards $+\infty+i$. On $\mathcal H$ the point $-t$ never lies in $(-\infty,0]$; put $(-t)^{-a}=\exp(-a\operatorname{Log}(-t))$ with the principal logarithm. Then for every sufficiently large integer $n$,

$$
[w^n](1-w)^{-a}=\frac{n^{a-1}}{2\pi i}\int_{\mathcal H}(-t)^{-a}\Bigl(1+\frac tn\Bigr)^{-n-1}dt .
$$

Here $n^{a-1}=\exp((a-1)\log n)$ with real $\log n$, and the integral along each of the two horizontal rays is an absolutely convergent improper integral.

## Depends on

- [Algebraic and logarithmic model functions](algebraic-logarithmic-models.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's theorem for a curve minus small circles](../../../../../Analysis/complex-analysis/cauchy-theory/residue-theorem/curve-integral-eq-sum-circle-integral.md)
- [Change of variables in a complex line integral](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/curve-integral-map-eq-comp-mul-deriv.md)
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)

## Proof outline

Write the coefficient by Cauchy's formula on the positively oriented circle $|w|=1/2$. The integrand $(1-w)^{-a}w^{-n-1}$ is holomorphic off $\{0\}\cup[1,\infty)$, so the circle can be replaced by a circle of radius $R>1$ with a notch that runs along both sides of $[1,R]$ at distance $1/n$ and turns around $w=1$ on its left. On $|w|=R$ the integrand is at most a constant times $R^{|\operatorname{Re}a|-n-1}$, so for $n>|\operatorname{Re}a|$ the circular part tends to $0$ as $R\to\infty$, and the two sides of the notch tend to absolutely convergent integrals along the two rays. The change of variable $w=1+t/n$ maps the resulting path onto $\mathcal H$, with $dw=dt/n$, $w^{-n-1}=(1+t/n)^{-n-1}$ and $(1-w)^{-a}=n^{a}(-t)^{-a}$, since $\operatorname{Log}(-t/n)=\operatorname{Log}(-t)-\log n$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009. The coefficient integral and its rescaling: [§VI.2, proof of Theorem VI.1, Eqs. (14)–(18) and Figure VI.2, pp. 381–382](https://ac.cs.princeton.edu/home/AC.pdf). The contour: [§B.3, Note B.8, Eq. (14), p. 745](https://ac.cs.princeton.edu/home/AC.pdf).
