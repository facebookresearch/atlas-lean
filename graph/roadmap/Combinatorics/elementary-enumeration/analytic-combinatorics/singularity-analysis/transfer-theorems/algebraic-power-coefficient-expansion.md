# Coefficient expansion of an algebraic power

Fix $a\in\mathbb C\setminus\{0,-1,-2,\ldots\}$ and use the branch $(1-w)^{-a}=M_{a,0}(w)$ normalised at $0$. There are polynomials $P_j$ in the exponent, of degree $2j$, with $P_0=1$, such that for each integer $J\ge0$,

$$
[w^n](1-w)^{-a}=\frac{n^{a-1}}{\Gamma(a)}\left(\sum_{j=0}^J\frac{P_j(a)}{n^j}+O(n^{-J-1})\right)\qquad(n\longrightarrow\infty).
$$

Here $n^{a-1}=\exp((a-1)\log n)$ with real $\log n$. The first three corrections are

$$
P_1(a)=\frac{a(a-1)}2,\qquad
P_2(a)=\frac{a(a-1)(a-2)(3a-1)}{24},\qquad
P_3(a)=\frac{a^2(a-1)^2(a-2)(a-3)}{48}.
$$

For positive integral $a=p$ the inverse-power expansion has no terms with $j\ge p$. For the excluded values $a=-m$ with $m\in\mathbb Z_{\ge0}$ the model is the polynomial $(1-w)^m$, so its coefficients are zero for $n>m$, rather than equivalent to a nonzero leading term.

## Depends on

- [Algebraic and logarithmic model functions](algebraic-logarithmic-models.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)

## Proof depends on

- [Rescaled Hankel integral for the coefficients of an algebraic power](algebraic-power-hankel-coefficient-integral.md)
- [Expansion of the rescaled Cauchy kernel](rescaled-cauchy-kernel-expansion.md)
- [Hankel integrals of a monomial against the algebraic kernel](hankel-monomial-integrals.md)
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)
- [Integrability of $e^{-t} t^n$ on $(0, \infty)$](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-integral/integrable-on-exp-neg-mul-pow.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Proof outline

For large $n$, write the coefficient as the rescaled Hankel integral over $\mathcal H$ and split $\mathcal H$ where $\operatorname{Re}t=(\log n)^2$. On $\mathcal H$, $|(-t)^{-a}|\le e^{\pi|\operatorname{Im}a|}|t|^{-\operatorname{Re}a}$. On the parts of the rays with $(\log n)^2\le\operatorname{Re}t\le n$, $|1+t/n|\ge1+\operatorname{Re}t/n\ge2^{\operatorname{Re}t/n}$, so the kernel $(1+t/n)^{-n-1}$ has modulus at most $2^{-\operatorname{Re}t}$; beyond $\operatorname{Re}t=n$ it is at most $(1+\operatorname{Re}t/n)^{-n-1}$. Integrating these bounds, rather than taking their supremum, shows that both parts are smaller than every fixed power of $n$. On the remaining part, where $|t|\le1+(\log n)^2$, replace the kernel by $e^{-t}\sum_{k\le K}q_k(t)n^{-k}$ from the kernel expansion. The error integrates to $O(n^{-K-1})$, because $e^{-\operatorname{Re}t}|t|^{-\operatorname{Re}a}(1+|t|)^{2K+2}$ is integrable along $\mathcal H$. Restoring the parts beyond $\operatorname{Re}t=(\log n)^2$ of the integrals with $e^{-t}$ again costs less than every power of $n$.

Each term $t^\ell n^{-k}$ then contributes, by the Hankel integrals of monomials, $(-1)^\ell(a-1)\cdots(a-\ell)\,n^{-k}/\Gamma(a)$ times the coefficient of $t^\ell$ in $q_k$; the sign $(-1)^\ell$ comes from $t^\ell=(-1)^\ell(-t)^\ell$. Hence

$$
P_k(a)=\sum_{\ell}(-1)^\ell\,[t^\ell]q_k(t)\,(a-1)(a-2)\cdots(a-\ell).
$$

The coefficient of $t^{2k}$ in $q_k$ is $1/(2^kk!)$ and $q_k$ has no term of higher degree, so $P_k$ has degree $2k$; the first three follow from $q_1$, $q_2$, $q_3$. For $a=p\in\mathbb Z_{>0}$ the binomial series gives $[w^n](1-w)^{-p}=(n+1)(n+2)\cdots(n+p-1)/(p-1)!$, a polynomial in $n$ of degree $p-1$, and comparing it with the expansion gives $P_j(p)=0$ for $j\ge p$. For $a=-m$ the binomial series is the polynomial $(1-w)^m$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.2, Eq. (11), p. 380](https://ac.cs.princeton.edu/home/AC.pdf); [Theorem VI.1, Eq. (13), footnote 2 and proof, pp. 381–383](https://ac.cs.princeton.edu/home/AC.pdf).
