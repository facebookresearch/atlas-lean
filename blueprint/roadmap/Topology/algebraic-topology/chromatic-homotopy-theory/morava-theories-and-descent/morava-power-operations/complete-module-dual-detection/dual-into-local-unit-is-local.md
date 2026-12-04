# Duals into a local unit are local and factor through localization

Assume additionally that R is K-local in Mod_R. For every X, its R-dual D_RX is K-local, and D_R(L_K^R X)≃D_RX. For a map between local modules, both iterated duals remain in the same local category.

## Proof sketch

If A is K-acyclic then A tensor_R X is K-acyclic by associativity over commutative R. Closed tensor/function adjunction gives Map_R(A,D_RX)=Map_R(A tensor_R X,R)=0 because R is local. The localization-unit equivalence for maps into a local target then gives D_R(L_K^R X)≃D_RX.

## Depends on

- [residue local module datum](residue-local-module-datum.md)

## Proof depends on

- [relative smash of module spectra](../../../relative-smash-of-module-spectra.md)

## Expansion

The unit R is local for the actual residue-algebra localization. For Morava R this needs the registered module-localization/residue or actual adic-tower comparison. It is not inferred from completeness of coefficients alone.

## Sources

- C.Rezk, The congruence criterion for power operations in Morava E-theory, HHA11(2)(2009)327–379. — [checked source](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), §3.5(a), p.335, functions into complete targets; exact closed tensor/function argument given here.
