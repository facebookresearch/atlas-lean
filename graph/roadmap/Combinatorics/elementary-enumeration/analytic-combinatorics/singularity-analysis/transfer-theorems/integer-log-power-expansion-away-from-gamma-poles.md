# Inverse-power expansion for integer logarithmic powers away from Gamma poles

Fix $a\in\mathbb C\setminus\{0,-1,-2,\ldots\}$ and an integer $k\ge0$. Let $L(w)=-\operatorname{Log}(1-w)$ and

$$
u_n=[w^n]\bigl((1-w)^{-a}L(w)^k\bigr).
$$

There are polynomials $E_j$, depending on $a$ and $k$ but not on a truncation order, each of degree at most $k$, such that for every integer $J\ge0$,

$$
u_n=\frac{n^{a-1}}{\Gamma(a)}\sum_{j=0}^{J}\frac{E_j(\log n)}{n^j}
+O\!\left(n^{\operatorname{Re}a-J-2}(\log n)^k\right)
\qquad(n\longrightarrow\infty).
$$

Here $n^{a-1}=\exp((a-1)\log n)$ uses the real logarithm of $n$; some leading coefficients of the $E_j$ may vanish. For the normalised model $M_{a,k}(w)=(1-w)^{-a}(L(w)/w)^k$, one has $[w^n]M_{a,k}(w)=u_{n+k}$, so its coefficient expansion uses $n+k$ in the displayed formula.

## Depends on

- [Algebraic and logarithmic model functions](algebraic-logarithmic-models.md)

## Proof depends on

- [Coefficients of integer logarithmic powers by parameter differentiation](log-power-parameter-derivative.md)
- [Stirling expansion in a complex sector](sectorial-stirling-expansion.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)
- [Recurrence of the gamma function](../../../../../Analysis/special-functions/gamma-function/gamma-function-recurrence.md)
- [Analyticity of the Gamma function](../../../../../Analysis/special-functions/gamma-function/digamma-and-trigamma-functions/analytic-at-gamma.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.2, Figure VI.4 and Eq. (25), pp. 386–387](https://ac.cs.princeton.edu/home/AC.pdf); [Note VI.7, Eq. (28), p. 389](https://ac.cs.princeton.edu/home/AC.pdf).
