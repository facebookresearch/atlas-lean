# Coefficient expansion in inverse powers of the logarithm

Fix $a,b\in\mathbb C$ and let $G(s)=1/\Gamma(s)$ denote the entire reciprocal gamma function. This includes its zero values at the nonpositive integers. For every integer $J\ge0$, the ordinary coefficients of the normalised model $M_{a,b}$ satisfy

$$
[w^n]M_{a,b}(w)=n^{a-1}(\log n)^b\left(
\sum_{j=0}^J \binom{b}{j}\,G^{(j)}(a)(\log n)^{-j}
+O((\log n)^{-J-1})\right).
$$

The binomial factor is the falling product of $j$ factors starting at $b$, divided by $j!$, and is $1$ for $j=0$. The powers of $n$ and of $\log n$ use their positive real bases for $n>1$. For $a\notin\{0,-1,-2,\ldots\}$, the term with $j=0$ gives the leading equivalent. At $a=-m$ with $m\in\mathbb Z_{\ge0}$, it vanishes; when $b\ne0$ the first nonzero term uses $bG'(-m)$ and has one less power of $\log n$. For $b=0$ at those exponents the model is a polynomial. If $b$ is a nonnegative integer, the inverse-logarithm sum has no terms with $j>b$; that termination does not assert an exact coefficient identity.



## Expansion

Follow the proof of Theorem VI.2 on a Hankel contour truncated at a fixed outer radius. In the coordinate $w=1+t/n$, justify replacing the Cauchy kernel by $e^{-t}$ on the central part with an integrated bound. Expand $(1-\operatorname{Log}(-t)/\log n)^b$ there under an integrable exponential majorant. The factor $(1+t/n)^{-b}$ from the normalisation gives an error smaller than each fixed inverse log power on that part. Bound the integrated tails up to the outer radius, including both positive and negative real powers of the logarithmic factor; keep the closing arc estimate separate. The expansion requires only these contour estimates for the specific integrand, not an absolute weighted kernel theorem for arbitrary weights.

For the logarithmic moments, justify parameter differentiation on the infinite Hankel rays with a locally uniform polynomial-times-exponential majorant. Use the analytic reciprocal gamma function, with the reciprocal recurrence showing that its zeros at the nonpositive integers are simple.

## Depends on

- [Algebraic and logarithmic model functions](algebraic-logarithmic-models.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)

## Proof depends on

- [Hankel integral for the reciprocal gamma function](hankel-reciprocal-gamma.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's theorem for a curve minus small circles](../../../../../Analysis/complex-analysis/cauchy-theory/residues-and-the-argument-principle/residue-theorem/curve-integral-eq-sum-circle-integral.md)
- [Change of variables in a complex line integral](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/curve-integral-map-eq-comp-mul-deriv.md)
- [Recurrence of the gamma function](../../../../../Analysis/special-functions/gamma-function/gamma-function-recurrence.md)
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)
- [Integrability of $e^{-t} t^n$ on $(0, \infty)$](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-integral/integrable-on-exp-neg-mul-pow.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.2, Theorem VI.2 and Eq. (21), p. 385](https://ac.cs.princeton.edu/home/AC.pdf); [Figure VI.4 and Eq. (24), pp. 386–387](https://ac.cs.princeton.edu/home/AC.pdf); [§B.3, simple gamma poles, p. 744](https://ac.cs.princeton.edu/home/AC.pdf) and [entire reciprocal gamma, Eq. (15), p. 746](https://ac.cs.princeton.edu/home/AC.pdf).
