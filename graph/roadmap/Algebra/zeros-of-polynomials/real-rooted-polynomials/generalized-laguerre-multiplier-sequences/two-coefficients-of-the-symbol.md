# The first two coefficients in the polynomial variable

Let $\alpha>-1$ be real. From a real sequence $(a_k)_{k\ge0}$ form the binomial transform $\lambda$ and the weighted series $p$. Assume that the support of $\lambda$ is not contained in two consecutive indices and write $T=T_{\alpha,\lambda}$ for the Laguerre diagonal operator. For $s\in\{1,-1\}$ suppose $G_T(sx,y)\in\mathcal{LP}_2(\mathbb R)$. Put

$$
q(y)=yp(y)+\frac{y(y+1)}{1+\alpha}p'(y).
$$

Then $p\in\mathcal{LP}_1(\mathbb R)$, and the part of $G_T(sx,y)$ of degree at most one in $x$ is $p(y)-sxq(y)\in\mathcal{LP}_2(\mathbb R)$. The sign condition on the real axis is

$$
s\bigl(p'(y)q(y)-p(y)q'(y)\bigr)\le0\qquad(y\in\mathbb R).
$$

## Depends on

- [The weighted series and the binomial transform](weighted-series-and-binomial-transform.md)
- [Nontrivial support for Laguerre multipliers](nontrivial-laguerre-support.md)
- [Diagonal action in the generalized Laguerre basis](laguerre-diagonal-operator.md)
- [The transcendental symbol of a polynomial operator](transcendental-symbol.md)
- [Laguerre–Pólya classes of entire functions](laguerre-polya-classes.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [The Laguerre symbol in terms of formal derivatives](derivatives-in-the-laguerre-symbol.md)
- [Acting on one variable by a nonnegative multiplier sequence](nonnegative-multipliers-in-one-variable.md), with weights supported at zero or at zero and one.
- [Pólya–Schur characterization of multiplier sequences](../../../../Combinatorics/symmetric-functions-q-analogues/minuscule-polynomials-of-type-a/multiplier-sequence-iff.md), for these two nonnegative sequences.
- [The Hermite–Biehler test for proper position](hermite-biehler-for-proper-position.md), applied to the real and imaginary parts of stable approximating polynomials.
- [Cauchy's estimate for derivatives](../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/cauchy-estimate-for-derivatives.md), for passage of the derivative inequality to the limit.

## Sources

- Petter Brändén and Elin Ottergren, [*A characterization of multiplier sequences for generalized Laguerre bases*](https://arxiv.org/pdf/1210.7151v2), arXiv:1210.7151v2 (20 April 2013), §2.1, (2.4) and the specialization at $x=i$, pp. 5–6, including the reflected case (2.6). The [arXiv listing](https://arxiv.org/abs/1210.7151v2) (read 19 December 2026) identifies this revision as accepted for *Constructive Approximation*. Journal edition: [*Constructive Approximation* **39** (2014), no. 3, 585–596](https://doi.org/10.1007/s00365-013-9204-4) (not read; unverified).
