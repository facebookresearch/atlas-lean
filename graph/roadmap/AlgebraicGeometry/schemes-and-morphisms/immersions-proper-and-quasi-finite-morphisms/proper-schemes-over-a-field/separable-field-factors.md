# Separable field factors for a geometrically reduced proper scheme

Let $X$ be proper and geometrically reduced over a field $k$. Write
$H^0(X,\mathcal O_X)\simeq\prod_C k_C$ as a $k$-algebra, with one finite field
extension $k_C/k$ for each connected component $C$ of $X$. Then every $k_C/k$ is
separable.

## Depends on

- [Proper morphisms](../proper-scheme-morphisms.md)
- [Geometrically reduced morphisms](geometrically-reduced-morphisms.md)
- [Scalars on global sections](../../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/coherent-curve-linear-series/global-scalar-map.md)
- [Degree of a field extension](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md)
- [Separable extensions](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extension.md)

## Proof depends on

- [Field factors of global sections on a reduced proper scheme](finite-field-factors.md)
- [Flat base change for sections](flat-base-change-for-sections.md), for extension
  from $k$ to an algebraic closure $\bar k$.
- [Testing geometric reducedness of an algebra over $\bar k$](../../../../RingTheory/algebras-and-differentials/tensor-products-and-base-change-of-algebras/tensor-products-of-reduced-algebras-and-domains/testing-after-algebraic-closure.md)
- [Separability of a geometrically reduced algebraic field extension](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/of-is-geometrically-reduced.md)

## Sources

- The Stacks Project, online edition of 19 December 2026, [Lemma 33.9.3(4), Tag 0BUG](https://stacks.math.columbia.edu/tag/0BUG)
  and its proof (not read; unverified)
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf),
  version 5.10, 2022, for the separability criterion for finite-dimensional algebras reduced
  after every field extension: Proposition 8.6(b) to (c), pp. 106–107 (not read; unverified)
- Mathlib, [Algebra.TensorProduct.piRight](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Pi.lean#L49-L57),
  for extension of scalars through a finite product.
