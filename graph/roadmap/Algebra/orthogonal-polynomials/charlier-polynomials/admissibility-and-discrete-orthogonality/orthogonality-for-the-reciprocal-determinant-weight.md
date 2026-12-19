# Charlier determinants are orthogonal for the reciprocal determinant weight

Let $a$ be a nonzero real number and $F=\{f_1<\cdots<f_k\}$ a finite set of positive integers, possibly empty (then $k=0$ and $\Omega_F^a=1$). With $u_F=\sum_{f\in F}f-\binom{k+1}{2}$, take the index set

$$\sigma_F=\{u_F,u_F+1,\ldots\}\setminus\{u_F+f:f\in F\}.$$

Write $c_m^a(x)=\sum_{j=0}^m(-a)^{m-j}\binom{x}{j}/(m-j)!$, the normalization in (2.24), and let $\Omega_F^a(x)=\det[c_{f_i}^a(x+j-1)]_{1\le i,j\le k}$. For $n\in\sigma_F$, use the row indices $d_0=n-u_F$ and $d_i=f_i$ for $1\le i\le k$. The transformed polynomial is

$$c_n^{a;F}(x)=\det[c_{d_i}^a(x+j)]_{0\le i,j\le k}.$$

Assume $\Omega_F^a(x)\ne0$ for **every** integer $x\ge0$. Then the polynomials $c_n^{a;F}$ with $n\in\sigma_F$ are pairwise orthogonal for the possibly signed discrete measure

$$\omega_{a;F}=\sum_{x=0}^{\infty}\frac{a^x}{x!\,\Omega_F^a(x)\Omega_F^a(x+1)}\,\delta_x.$$

Here $\delta_x$ is unit mass at $x$: orthogonality means that the integral of $c_n^{a;F}c_m^{a;F}$ against $\omega_{a;F}$ is zero for distinct indices. If $a<0$, this measure is not positive. If $a>0$, it is positive exactly when every maximal consecutive run in $F$ has even length. The sum defining $\omega_{a;F}$ starts at zero; it is not the shifted measure $\rho_a^F$ of (3.16).

## Depends on

- [Even runs characterize positivity of the shifted Charlier measure](even-runs-and-the-casorati-sign.md), for admissibility, the normalization and the Casorati determinant; the present statement also permits negative parameters.
- [Binomial polynomial](../../../../Combinatorics/polytopes-simplicial-complexes/ehrhart-polynomials-with-roots-on-the-canonical/binomial-polynomial.md), for the falling binomial polynomials.
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for the two shifted determinants.
- [Point mass on a measurable set](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md), for $\delta_x$.
- [Vector measures, including real and complex measures](../../../../MeasureTheory/signed-vector-measures/total-variation-of-scalar-measures/scalar-measure.md), for $\omega_{a;F}$ as a real-valued measure that may be signed.

## Proof depends on

- [Even runs characterize positivity of the shifted Charlier measure](even-runs-and-the-casorati-sign.md), for the positive-parameter sign test in Lemma 4.3.
- [A polynomial over an integral domain has at most as many roots as its degree](../../../zeros-of-polynomials/card-roots-le-degree.md), for the impossibility of infinitely many distinct real zeros of the nonzero Casorati polynomial.
- Durán, Theorem 3.3 (v3, pp. 17–18): the transformed polynomials are eigenfunctions of the same difference operator, with distinct eigenvalues indexed by $n\in\sigma_F$.
- Durán, Lemmas 2.4–2.5 (p. 9) and proof of Theorem 4.4 (p. 24): the weight and the shift coefficients satisfy the symmetry and boundary identities, so distinct eigenvalues give orthogonality for the measure’s bilinear form.

## Expansion

Formalize Theorem 4.4, arXiv:1309.1175v3, p. 24, with the nonvanishing hypothesis in both sign cases. Use the eigenvalue argument on the span of the indexed polynomials, without assuming that the weight is positive.

## Sources

- Antonio J. Durán, [*Exceptional Charlier and Hermite orthogonal polynomials*](https://doi.org/10.1016/j.jat.2014.03.004), *Journal of Approximation Theory* **182** (2014), 29–58. Locators in the author’s [arXiv:1309.1175v3](https://arxiv.org/pdf/1309.1175v3): (2.16), (2.18), p. 13; (2.24), p. 14; Definition 3.1 and (3.1), p. 15; (3.6), p. 16; Theorem 4.4 and (4.2), p. 24.
