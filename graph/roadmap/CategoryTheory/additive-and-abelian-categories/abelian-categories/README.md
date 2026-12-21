# Abelian categories

An abelian structure on a category $C$ consists of a preadditive structure (abelian hom groups and biadditive composition), finite products, kernels and cokernels, with every monomorphism a kernel and every epimorphism a cokernel.

## Idea

For modules, an injection identifies its source with the kernel of the quotient map. The normality conditions require this behaviour and its dual for arbitrary abelian categories.

## Statements

- [Abelian categories: definition](statement.md) — `CategoryTheory.Abelian`.

## In Mathlib

- [A formulation of the abelian axioms without prescribed addition (`NonPreadditiveAbelian`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/NonPreadditive.lean#L72 "CategoryTheory.NonPreadditiveAbelian")
- [The opposite of an abelian category is abelian](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/Opposite.lean#L29 "CategoryTheory.instAbelianOpposite")
- [Transporting an abelian structure through an equivalence (`abelianOfEquivalence`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/Transfer.lean#L110 "CategoryTheory.abelianOfEquivalence")
- [The abelian structure on a functor category with abelian target (`functorCategoryAbelian`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/FunctorCategory.lean#L91 "CategoryTheory.Abelian.functorCategoryAbelian")
- [Abelianness of a full subcategory containing zero and closed under kernels, cokernels and finite products](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/Subcategory.lean#L59 "CategoryTheory.ObjectProperty.instAbelianFullSubcategoryOfContainsZeroOfIsClosedUnderKernelsOfIsClosedUnderCokernelsOfIsClosedUnderFiniteProducts")
