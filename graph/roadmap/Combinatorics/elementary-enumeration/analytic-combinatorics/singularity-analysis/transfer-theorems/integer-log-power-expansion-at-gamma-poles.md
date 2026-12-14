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

(For $k=0$, excluded above, the function $(1-w)^m$ is a polynomial, so $u_n=0$ for $n>m$.) For the normalised model $M_{-m,k}(w)=(1-w)^m(L(w)/w)^k$, one has $[w^n]M_{-m,k}(w)=u_{n+k}$.

## Depends on

- [Algebraic and logarithmic model functions](algebraic-logarithmic-models.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)

## Proof depends on

- [Coefficients of integer logarithmic powers by parameter differentiation](log-power-coefficient-as-parameter-derivative.md)
- [Stirling expansion in a complex sector](sectorial-stirling-expansion.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)
- [Recurrence of the gamma function](../../../../../Analysis/special-functions/gamma-function/gamma-function-recurrence.md)
- [Analyticity of the Gamma function](../../../../../Analysis/special-functions/gamma-function/digamma-and-trigamma-functions/analytic-at-gamma.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)

## Proof

Proceed as for exponents away from the poles, on a closed disc $D$ about $-m$ that contains no other pole, multiplying by the entire reciprocal $1/\Gamma$ instead of dividing by $\Gamma$. For $n>m$, the remainder and every coefficient of the undifferentiated expansion of $n^{1-s}B_n(s)$ carry the factor $1/\Gamma(s)$, which vanishes at $-m$. So in the Leibniz expansion of $B_n^{(k)}(-m)$ the $(\log n)^k$ term drops out of both the main terms and the error, leaving polynomials of degree at most $k-1$. For $k=1$, only the factor $s+m$ of $B_n(s)=\prod_{j=0}^{n-1}(s+j)/n!$ vanishes at $-m$, so $u_n=B_n'(-m)=(-1)^m m!\,(n-m-1)!/n!$ for $n>m$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.2, Figure VI.4 and Eqs. (26)–(27), pp. 386–387](https://ac.cs.princeton.edu/home/AC.pdf); [Note VI.7, Eq. (28), p. 389](https://ac.cs.princeton.edu/home/AC.pdf).
