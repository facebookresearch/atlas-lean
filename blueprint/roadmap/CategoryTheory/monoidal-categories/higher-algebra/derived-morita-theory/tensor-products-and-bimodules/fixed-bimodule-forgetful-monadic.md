# Forgetting a fixed-algebra bimodule is monadic

For associative algebras A,B in a monoidal infinity-category C, U_(A,B):Bimod_(A,B)(C)→C
is monadic. Its monad is X↦A⊗X⊗B, with multiplication supplied by A and B and unit
supplied by their units.

## Proof sketch

Forgetting the actions is conservative. A U-split simplicial diagram is an absolute
monoidal colimit in C, so the fixed-bimodule sifted-colimit criterion lifts it and
preserves its realization. Barr–Beck identifies the resulting category with the coherent
algebra category of the displayed free/forgetful monad.

## Depends on

- [Free fixed-algebra bimodules are left adjoint to forgetting](fixed-bimodule-free-adjunction.md)
- [Comparison functor of an adjunction](../../../../higher-categories/infinity-category-theory/adjunctions-and-monadicity/monadic-comparison-functor.md)

## Proof depends on

- [Fixed-algebra bimodule colimits are created for monoidal sifted diagrams](fixed-bimodule-sifted-colimits.md)
- [A split augmented simplicial object is an absolute colimit](../../../../higher-categories/infinity-category-theory/limits-and-kan-extensions/split-augmented-simplicial-colimit.md)
- [Barr–Beck–Lurie monadicity](../../../../higher-categories/infinity-category-theory/adjunctions-and-monadicity/barr-beck-lurie-monadicity.md)

## Sources

- Rune Haugseng, The higher Morita category of En-algebras, Geometry & Topology 21 (2017), DOI 10.2140/gt.2017.21.1631 — [checked edition](https://arxiv.org/pdf/1412.8459v3), Corollary 4.49(iii), using Corollaries 4.46/4.48.
