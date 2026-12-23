# Effective size for an X-linked locus

Consider a dioecious population with $N_f$ females and $N_m$ males in every generation, at an X-linked neutral locus. A daughter
receives a uniformly chosen X of a uniformly chosen mother and the X of a uniformly chosen father; a son receives a uniformly
chosen X of a uniformly chosen mother; all choices are independent. Let $h_A, h_B, h_C, h_D$ be the probabilities that two distinct
X copies are not identical by descent when they are, respectively, the two copies in one female, copies in two different
females, one copy in a female and one in a male, and copies in two different males. Conditioning on the parents shows that
$(h_A, h_B, h_C, h_D)$ evolves by a linear map whose limit as $N_f, N_m \to \infty$ has leading eigenvalue $1$, with right eigenvector
$(1, 1, 1, 1)$ and left eigenvector $(0, 4, 4, 1)$. First-order perturbation in $1/N_f$ and $1/N_m$ gives the leading eigenvalue

$$\lambda = 1 - \frac19\Bigl(\frac{2}{N_f} + \frac{1}{N_m}\Bigr) + O\bigl(N_f^{-2} + N_m^{-2}\bigr),$$

so the [eigenvalue effective size](effective-population-size-definitions.md) is

$$N_e = \frac{1}{2(1 - \lambda)} = \frac{9 N_f N_m}{4 N_m + 2 N_f}\,(1 + o(1)) .$$

With equal numbers, $N_f = N_m = N/2$, there are $\frac32 N$ X copies, and the effective size in diploids is asymptotically $\frac34 N$.

## Depends on

- [Identity by descent under a Wright–Fisher genealogy](identical-by-descent.md) (the ancestral-copy criterion)
- [Population trajectory](../../population-dynamics/structured-population-models-and-demography/matrix-population-models/traj.md) (constant matrix)
- [Eigenvector of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)
- [Inbreeding, variance and eigenvalue effective population sizes](effective-population-size-definitions.md)

## Proof depends on

- [Trajectory of a density-independent model](../../population-dynamics/structured-population-models-and-demography/matrix-population-models/traj-eq-mat-product-mul-vec.md)
- [Perron–Frobenius theorem for primitive nonnegative matrices](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md) (finite population)
- [Eigenvalues are the roots of the characteristic polynomial](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/has-eigenvalue-iff-is-root-charpoly.md)
- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [Caswell's sensitivity formula](../../population-dynamics/structured-population-models-and-demography/matrix-population-models/eigenvalue-sensitivity.md)
- [Taylor's theorem with the Lagrange remainder](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)

## Expansion

The X-linked results to supply are the four-state recursion for non-identity by descent and the expansion of its leading eigenvalue with a quadratic remainder.

## Related topics

- [One generation of X-linked transmission](../unequal-allele-frequencies-in-the-sexes-and-x-li/step.md) (allele frequencies without drift)
- [Effective population size with separate sexes](effective-size-with-separate-sexes.md) (autosomal locus)

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics*, University of Washington (2019 edition), <https://felsenst.github.io/pgbook/pgbook.pdf>, Section VI.6 (the recursion method with non-identity probabilities within and between individuals). The X-linked recursion and its eigenvalue are derived above.
  See Section I.9, pp. 18–19, (I-35)–(I-37), for X inheritance and Section VI.6, pp. 265–266, (VI-25)–(VI-31), for the non-identity multiplier and effective-size convention. The separate-sex model in (VI-32)–(VI-36), pp. 266–267, is autosomal.
