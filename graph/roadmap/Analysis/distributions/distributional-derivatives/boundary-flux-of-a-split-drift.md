# Boundary flux of a split first-order drift

Let $\Omega\subset\mathbb R^d$ be bounded with smooth boundary and let $\nu$ be its inward unit normal. For real coefficients and a real function $u$, all smooth up to the boundary, consider the split divergence-form expression

$$Lu=\sum_{j,k}\partial_k(a_{jk}\partial_j u)+\tfrac12\sum_j\bigl[\partial_j(b_j u)+b_j\partial_j u\bigr]+cu.$$

For every $\varphi\in C^1(\overline\Omega)$, not necessarily vanishing near $\partial\Omega$, a solution of $Lu=f$ satisfies

$$\int_\Omega f\varphi\,dx=\int_\Omega\Bigl(-\sum_{j,k}a_{jk}\partial_ju\,\partial_k\varphi+\tfrac12\sum_j\bigl(-b_ju\,\partial_j\varphi+b_j\partial_ju\,\varphi\bigr)+cu\varphi\Bigr)dx+\int_{\partial\Omega}h\varphi\,dS,$$

where the outward flux datum is

$$h=-\sum_{j,k}a_{jk}\partial_j u\,\nu_k-\tfrac12 u\sum_j b_j\nu_j.$$

Only the divergence half of the drift enters this datum. In particular, prescribing zero flux for $L$ does not in general mean that the principal second-order part alone has zero normal flux.

## Depends on

- [Interior weak form of a split drift](interior-weak-form-of-a-split-drift.md): $L$ is that page's split operator and the volume integrand on the right of the identity is its weak-form integrand, here tested against $\varphi\in C^1(\overline\Omega)$.
- [Continuous derivatives up to the boundary](../../potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md): the boundary values of the indicated derivatives and fluxes are taken from inside the domain.
- [Normal derivative along a defining function](../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/normal-deriv.md): the outward normal in the usual flux convention is the negative of the inward normal used here.

## Proof depends on

- [Unification of Green's, Stokes', divergence, and Cauchy integral theorems](../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md): collect the differentiated terms as the divergence of $F$ with components $F_k=\sum_j a_{jk}\partial_j u+\tfrac12 b_k u$. the outward unit normal is $-\nu$, so the divergence theorem gives the stated boundary term in dimensions at least two.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): on an interval the boundary contribution is the right-end value minus the left-end value of the product of the flux with the test function.
- [Product rule for partial derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): expand $\operatorname{div}(\varphi F)$ for a test $\varphi$. The undifferentiated half $\tfrac12 b\cdot\nabla u$ and the term $cu$ are volume terms only.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=356), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.4.1, Examples 11.4.1 (part 2) and 11.4.2, (11.4.3)–(11.4.5), p. 346; the normal is explicitly inward and tests need not vanish near the boundary on p. 347. The displayed datum uses (11.4.5), not a choice of sign inferred from the subsequent weak identity.
