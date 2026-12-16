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



## Expansion

Follow the source’s rescaled coefficient integral, Eqs. (18)–(20). Establish the large-circle limit for sufficiently large $n$ before using the unbounded rays. Separate the finite expansion of $(1+t/n)^{-n-1}$ on $\operatorname{Re}t\le (\log n)^2$ from the integrated error: on the central part an exponential times a polynomial in $|t|$ must dominate the remainder after including $(-t)^{-a}$. On the rays beyond the cutoff, split again at $\operatorname{Re}t=n$ and bound the integrated tail, not just the pointwise supremum. These are proof obligations for the displayed fixed-exponent coefficient expansion, not a separate weighted kernel theorem.

Evaluate each expanded term by the reciprocal gamma integral and recurrence. In doing so, keep the sign in $t^d=(-1)^d(-t)^d$ when a degree-$d$ monomial is converted to the Hankel integral. For the polynomial case and termination use the exact Taylor coefficients of the complex binomial series.

## Depends on

- [Algebraic and logarithmic model functions](algebraic-logarithmic-models.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)

## Proof depends on

- [Hankel integral for the reciprocal gamma function](hankel-reciprocal-gamma.md)
- [Recurrence of the gamma function](../../../../../Analysis/special-functions/gamma-function/gamma-function-recurrence.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's theorem for a curve minus small circles](../../../../../Analysis/complex-analysis/cauchy-theory/residues-and-the-argument-principle/residue-theorem/curve-integral-eq-sum-circle-integral.md)
- [Change of variables in a complex line integral](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/curve-integral-map-eq-comp-mul-deriv.md)
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)
- [Integrability of $e^{-t} t^n$ on $(0, \infty)$](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-integral/integrable-on-exp-neg-mul-pow.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.2, Eq. (11), p. 380](https://ac.cs.princeton.edu/home/AC.pdf); [Theorem VI.1, Eq. (13), footnote 2 and proof, pp. 381–383](https://ac.cs.princeton.edu/home/AC.pdf); [Note VI.3, p. 384](https://ac.cs.princeton.edu/home/AC.pdf).
