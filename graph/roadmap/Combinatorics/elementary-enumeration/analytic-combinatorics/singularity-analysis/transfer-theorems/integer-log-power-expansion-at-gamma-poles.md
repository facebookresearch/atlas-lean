# Inverse-power expansion for integer logarithmic powers at Gamma poles

Fix $m\in\mathbb Z_{\ge0}$ and an integer $k\ge1$. Let $L(w)=-\operatorname{Log}(1-w)$ and

$$
u_n=[w^n]\bigl((1-w)^mL(w)^k\bigr).
$$

There are polynomials $F_j$, depending on $m$ and $k$ but not on a truncation order, each of degree at most $k-1$, such that for every integer $J\ge0$,

$$
u_n=n^{-m-1}\sum_{j=0}^{J}\frac{F_j(\log n)}{n^j}
+O\!\left(n^{-m-J-2}(\log n)^{k-1}\right)
\qquad(n\longrightarrow\infty).
$$

Some leading coefficients of the $F_j$ may vanish. In the case $k=1$, for every $n>m$ the coefficient is exactly

$$
[w^n]\bigl((1-w)^mL(w)\bigr)
=(-1)^m\frac{m!}{n(n-1)\cdots(n-m)}.
$$

For $k=0$, the function $(1-w)^m$ is a polynomial and its coefficient sequence is zero for $n>m$. For the normalised model $M_{-m,k}(w)=(1-w)^m(L(w)/w)^k$, one has $[w^n]M_{-m,k}(w)=u_{n+k}$.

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

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.2, Figure VI.4 and Eqs. (26)–(27), pp. 386–387](https://ac.cs.princeton.edu/home/AC.pdf); [Note VI.7, Eq. (28), p. 389](https://ac.cs.princeton.edu/home/AC.pdf).
