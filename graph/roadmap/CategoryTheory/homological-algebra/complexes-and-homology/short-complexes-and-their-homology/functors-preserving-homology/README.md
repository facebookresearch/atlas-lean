# Functors preserving homology

For categories with zero morphisms and a functor preserving zero maps, preservation of homology requires preservation, for every arrow $f$, of its kernel and its cokernel (respectively the equalizer and coequalizer of $f$ and the parallel zero arrow), whenever the corresponding limiting or colimiting cone exists.

## Idea

These two preservation tests address different steps: passing to cycles and quotienting by boundaries. Preservation of only one is not the definition.

## Statements

- [Functors preserving homology — definition](statement.md) (`CategoryTheory.Functor.PreservesHomology`)

## In Mathlib

- [Relate preservation of homology to exactness and preservation of finite limits and colimits for additive functors between abelian categories (`CategoryTheory.Functor.exact_tfae`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ShortComplex/ExactFunctor.lean#L215 "CategoryTheory.Functor.exact_tfae")
