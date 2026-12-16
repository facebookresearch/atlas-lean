# Inverse-power coefficient expansion for integer logarithmic powers

Fix $a\in\mathbb C$ and an integer $k\ge0$. Let $L(w)=-\operatorname{Log}(1-w)$ and $u_n=[w^n]((1-w)^{-a}L(w)^k)$. There are polynomials $Q_j$ such that, for every integer $J\ge0$,

$$
 u_n=n^{a-1}\sum_{j=0}^J n^{-j}Q_j(\log n)
 +O\bigl(n^{\operatorname{Re}a-2-J}(\log n)^d\bigr)
 \qquad(n\longrightarrow\infty),
$$

The polynomials $Q_j$ depend on $a,k$, not on the truncation $J$. The factor $n^{a-1}$ uses the real logarithm of $n$. Here $d=k$ if $a\notin\{0,-1,-2,\ldots\}$, and $d=k-1$ if $a\in\{0,-1,-2,\ldots\}$ and $k\ge1$. In each case the $Q_j$ have degree at most $d$; some leading coefficients can vanish. When $a=-m$ with $m\in\mathbb Z_{\ge0}$ and $k=0$ the sequence is eventually zero instead. For the normalised model with $H=L/w$, the coefficient $[w^n]M_{a,k}(w)$ uses $u_{n+k}$, not $u_n$.



## Expansion

Use the sectorial Stirling expansion at $n+s-1$ and $n$ on any fixed closed parameter disc about $a$. Taking the ratio and expanding the elementary factors gives an inverse-power expansion for $n^{1-s}\Gamma(n+s)/\Gamma(n+1)$ with a holomorphic residual bounded by $O(n^{-J-1})$ uniformly on the disc. Use analyticity of Gamma off its poles for the shifted numerator. Multiply by the entire reciprocal $G(s)=1/\Gamma(s)$ to obtain the expansion for $n^{1-s} B_n(s)$, including discs centred at poles. This provides uniformity before differentiation and is stronger than fixed-$a$ asymptotics.

Use Cauchy estimates on that disc to bound each of the first $k$ derivatives of the normalised residual at $a$. Then apply Leibniz to the factor $n^{s-1}$ before using the coefficient identity. At a pole $a=-m$, both the residual itself and all the undifferentiated normalised expansion coefficients vanish there for $n>m$, since each has a factor $G(a)$. Hence the largest possible log degree in the main terms **and the error** is $k-1$.

## Depends on

- [Algebraic and logarithmic model functions](algebraic-logarithmic-models.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)

## Proof depends on

- [Coefficients of integer logarithmic powers by parameter differentiation](log-power-parameter-derivative.md)
- [Stirling expansion in a complex sector](sectorial-stirling-expansion.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)
- [Recurrence of the gamma function](../../../../../Analysis/special-functions/gamma-function/gamma-function-recurrence.md)
- [Analyticity of the Gamma function](../../../../../Analysis/special-functions/gamma-function/digamma-and-trigamma-functions/analytic-at-gamma.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.2, Figure VI.4 and Eqs. (25), (27), pp. 386–387](https://ac.cs.princeton.edu/home/AC.pdf); [Note VI.7, Eq. (28), p. 389](https://ac.cs.princeton.edu/home/AC.pdf).
