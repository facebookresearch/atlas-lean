# Injective objects by extension

An object $I$ in a category is injective if for every monomorphism $m:A\to B$ and every arrow $a:A\to I$, there exists $b:B\to I$ with $b\circ m=a$.

## Idea

Think of a map defined only on a subobject. Injectivity asks for an extension but does not make the extension unique.

## Statements

- [Injective objects by extension](statement.md) (`CategoryTheory.Injective`)

## In Mathlib

- Recognizing injectives in an abelian category by finite-colimit preservation of additive Yoneda: [`CategoryTheory.injective_of_preservesFiniteColimits_preadditiveYonedaObj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/Injective/Basic.lean#L48 "CategoryTheory.injective_of_preservesFiniteColimits_preadditiveYonedaObj").
- In a preadditive category, an object is injective iff its additive Yoneda functor preserves epimorphisms: [`CategoryTheory.Injective.injective_iff_preservesEpimorphisms_preadditiveYoneda_obj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Preadditive/Yoneda/Injective.lean#L40 "CategoryTheory.Injective.injective_iff_preservesEpimorphisms_preadditiveYoneda_obj").
