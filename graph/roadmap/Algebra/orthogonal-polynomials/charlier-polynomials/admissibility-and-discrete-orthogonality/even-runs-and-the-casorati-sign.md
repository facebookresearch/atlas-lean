# Even runs characterize positivity of the shifted Charlier measure

Let $a>0$ be real. List a finite set of positive integers as $F=\{f_1<\cdots<f_k\}$, and put $u_F=\sum_{f\in F}f-\binom{k+1}{2}$. The set $F$ may be empty, with $k=0$, $u_F=0$ and the empty determinant equal to $1$. Call $F$ *admissible* if each maximal run of consecutive integers in $F$ has even length.

Use the Charlier normalization

$$c_m^a(x)=\frac{1}{m!}\sum_{j=0}^{m}(-a)^{m-j}\binom mj\binom xj j!,\qquad m\ge0,$$

where $\binom xj$ is the falling binomial polynomial. Form the Casorati determinant $\Omega_F^a(x)=\det[c_{f_i}^a(x+j-1)]_{1\le i,j\le k}$. With $\delta_x$ the point mass at $x$, define the shifted measure

$$\rho_a^F=\sum_{x=u_F}^{\infty}\left(\prod_{f\in F}(x-u_F-f)\right)\frac{a^{x-u_F}}{(x-u_F)!}\,\delta_x.$$

The following conditions are equivalent:

1. $\rho_a^F$ is a positive measure: none of its masses is negative.
2. $F$ is admissible.
3. $\Omega_F^a(n)\Omega_F^a(n+1)>0$ for every integer $n\ge0$.

The third condition is strict and tests adjacent values, not just whether the determinant is nonzero at each point.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), for polynomials over the real numbers.
- [Binomial polynomial](../../../../Combinatorics/polytopes-simplicial-complexes/ehrhart-polynomials-with-roots-on-the-canonical/binomial-polynomial.md), with zero translation, for $\binom{x}{j}$.
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for the determinant of the shifted evaluations.
- [Point mass on a measurable set](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md), for $\delta_x$.
- [Vector measures, including real and complex measures](../../../../MeasureTheory/signed-vector-measures/total-variation-of-scalar-measures/scalar-measure.md), for $\rho_a^F$ as a real-valued measure that may be signed.

## Proof depends on

- [Even runs and the sign of a product over a finite set](even-runs-and-the-sign-of-a-shifted-product.md), for the equivalence of 1 and 2
- Durán, Lemmas 2.7–2.8 (p. 11), duality (3.14) and norm formula (4.1): the signs of the norms for the modified Charlier measure translate into signs of consecutive Casorati determinants. For the reverse implication, the moment-determinacy argument uses the entire Fourier transform of $\rho_a^F$ (pp. 23–24).

## Expansion

The equivalence of 1 and 2 has [its page](even-runs-and-the-sign-of-a-shifted-product.md). What is left is the equivalence with 3, through the steps from Durán listed under Proof depends on, arXiv:1309.1175v3, Lemma 4.3, p. 23. Keep the shift by $u_F$ in the measure and the unshifted nonnegative lattice in the determinant condition.

## Sources

- Antonio J. Durán, [*Exceptional Charlier and Hermite orthogonal polynomials*](https://doi.org/10.1016/j.jat.2014.03.004), *Journal of Approximation Theory* **182** (2014), 29–58. Locators in the author’s [arXiv:1309.1175v3](https://arxiv.org/pdf/1309.1175v3): (2.16), p. 13; (2.24), p. 14; (3.6), p. 16; (3.16), p. 17; Definition 4.2 and Lemma 4.3, p. 23, proof through p. 24.
