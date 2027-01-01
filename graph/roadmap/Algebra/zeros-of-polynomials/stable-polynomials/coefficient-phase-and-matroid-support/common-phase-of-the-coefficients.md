# A common phase for the nonzero coefficients

Let $E$ be a finite set of variables and write $P(z)=\sum_{\alpha}a_\alpha z^\alpha$ with complex coefficients. Assume $P$ is homogeneous of degree $r$: $a_\alpha$ can be nonzero only if $\sum_{e\in E}\alpha_e=r$. Let $H=\{w\in\mathbb C:\operatorname{Re}w>0\}$. In the convention of Choe, Oxley, Sokal and Wagner, $P$ has the **half-plane property** if it is identically zero or if $P(z)\ne0$ for every $z\in H^E$.

If $P$ has this property, then for any two nonzero coefficients $a_\alpha$ and $a_\beta$,

$$
\frac{a_\alpha}{a_\beta}\in\mathbb R_{>0}.
$$

In other words, there is one complex scalar of modulus $1$ by which all the coefficients can be multiplied to make every nonzero coefficient positive real. For $P=0$ there are no nonzero coefficients to compare. No bound of one on the individual variable degrees is needed.

## Depends on

- Choe–Oxley–Sokal–Wagner, §2.1 (arXiv v2, pp. 10–11), for total degree, the monomial coefficients and the open right-half-plane convention.
- [Homogeneous polynomials of degree $d$](../../../../Combinatorics/matroid-theory/lorentzian-polynomials/h.md) describes the real coefficient space; here homogeneity imposes the same total-degree condition over $\mathbb C$.

## Proof depends on

- Corollary 2.10 (v2, p. 15) preserves the half-plane property when taking the coefficient of a chosen power of one variable. In the proof of Theorem 6.1, induction gives a common phase within each nonzero coefficient polynomial.
- [Univariate specialization](../univariate-specialization.md) and Proposition 5.2 (v2, p. 37): leaving one variable free and setting all the others to $1$ yields a polynomial whose zeros are real and nonpositive when $P$ is nonzero.

## Expansion

The specialization evaluates each coefficient polynomial at the all-ones tuple. The terms in a nonzero coefficient polynomial already have one phase, so their sum does not cancel. Factoring the specialized polynomial using its nonpositive real zeros then shows that these phases agree across the different powers of the free variable.

## Related results

- [Stable polynomials](../is-stable.md) uses the open **upper** half-plane and strict nonvanishing. Here the half-plane is the open **right** one and the definition separately includes $P=0$.

## Sources

- Y.-B. Choe, J. G. Oxley, A. D. Sokal and D. G. Wagner, [*Homogeneous multivariate polynomials with the half-plane property*](https://doi.org/10.1016/S0196-8858(03)00078-2), *Advances in Applied Mathematics* **32** (2004), nos. 1–2, 88–187. Locators refer to [arXiv:math/0202034v2](https://arxiv.org/pdf/math/0202034v2): §2.1, pp. 10–11; the same-phase definition and Theorem 6.1, p. 41; proof, pp. 41–42.
