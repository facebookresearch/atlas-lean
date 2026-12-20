# Projective objects by lifting

An object $P$ of a category is projective if every arrow $a:P\to B$ lifts along every epimorphism $e:A\to B$, meaning $a=e\circ b$ for some $b:P\to A$.

## Idea

For a free module, choose a preimage of the image of each basis vector. The lifting condition captures the existence of this kind of choice without specifying a basis.

## Statements

- [Projective objects by lifting](statement.md) (`CategoryTheory.Projective`)

## In Mathlib

- Recognizing projectives in an abelian category by finite-colimit preservation of additive coyoneda: [`CategoryTheory.projective_of_preservesFiniteColimits_preadditiveCoyonedaObj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/Projective/Basic.lean#L43 "CategoryTheory.projective_of_preservesFiniteColimits_preadditiveCoyonedaObj").
- In a category with a zero object and zero morphisms, $P$ is projective iff $0\to P$ has the left lifting property against every epimorphism: [`CategoryTheory.projective_iff_llp_epimorphisms_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Preadditive/Projective/LiftingProperties.lean#L58 "CategoryTheory.projective_iff_llp_epimorphisms_zero").
- In a preadditive category, an object is projective iff its additive coyoneda functor preserves epimorphisms: [`CategoryTheory.Projective.projective_iff_preservesEpimorphisms_preadditiveCoyoneda_obj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Preadditive/Yoneda/Projective.lean#L37 "CategoryTheory.Projective.projective_iff_preservesEpimorphisms_preadditiveCoyoneda_obj").
