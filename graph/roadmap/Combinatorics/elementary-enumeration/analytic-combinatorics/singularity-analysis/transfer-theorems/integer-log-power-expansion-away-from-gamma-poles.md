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
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)

## Proof depends on

- [Coefficients of integer logarithmic powers by parameter differentiation](log-power-coefficient-as-parameter-derivative.md)
- [Stirling expansion in a complex sector](sectorial-stirling-expansion.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)
- [Recurrence of the gamma function](../../../../../Analysis/special-functions/gamma-function/gamma-function-recurrence.md)
- [Analyticity of the Gamma function](../../../../../Analysis/special-functions/gamma-function/digamma-and-trigamma-functions/analytic-at-gamma.md)

## Proof

Fix a closed disc $D$ about $a$ that contains no pole of $\Gamma$, and let $B_n(s)$ be as on the page on parameter differentiation, so that $u_n=B_n^{(k)}(a)$. Use the sectorial Stirling expansion at $n+s-1$ and at $n$. Taking the ratio and expanding the elementary factors gives an inverse-power expansion of $n^{1-s}\Gamma(n+s)/\Gamma(n+1)$ whose remainder after the $n^{-J}$ term is $O(n^{-J-1})$ uniformly for $s\in D$. Dividing by $\Gamma(s)$, which is analytic and nonzero on $D$, gives the same for $n^{1-s}B_n(s)$. Cauchy estimates on $D$ bound the first $k$ derivatives of that remainder at $a$ by $O(n^{-J-1})$. Apply the Leibniz rule to $B_n(s)=n^{s-1}\cdot n^{1-s}B_n(s)$, using $\frac{d^i}{ds^i}n^{s-1}=n^{s-1}(\log n)^i$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.2, Figure VI.4 and Eq. (25), pp. 386–387](https://ac.cs.princeton.edu/home/AC.pdf); [Note VI.7, Eq. (28), p. 389](https://ac.cs.princeton.edu/home/AC.pdf).
