# Finite effective epimorphic families in the coherent topology

Let $C$ be precoherent: after changing base along any arrow, a finite effective epimorphic family can be refined by another such family. Here effective means that compatible maps out of the members descend uniquely to a map out of the common target. For an object $X$ and a sieve $S$ on $X$, $S$ covers in the coherent topology exactly when it contains every arrow of some finite effective epimorphic family with target $X$.

## Idea

One needs a single finite witness inside the sieve, not finiteness of the entire sieve. Its other arrows may include arbitrarily many refinements.

## Statements

- [Finite effective epimorphic families in the coherent topology](statement.md) — `CategoryTheory.coherentTopology.mem_sieves_iff_hasEffectiveEpiFamily`.

## In Mathlib

- [Generating the coherent topology — `CategoryTheory.coherentTopology`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Coherent/Basic.lean#L81 "CategoryTheory.coherentTopology")
- [The sheaf test on finite effective epimorphic families — `CategoryTheory.isSheaf_coherent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Coherent/CoherentSheaves.lean#L31 "CategoryTheory.isSheaf_coherent")
- [Comparison with the extensive and regular topologies — `CategoryTheory.extensive_regular_generate_coherent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Coherent/Comparison.lean#L60 "CategoryTheory.extensive_regular_generate_coherent")
- [Transporting coherent sheaves across equivalences — `CategoryTheory.Equivalence.sheafCongrPrecoherent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Coherent/Equivalence.lean#L51 "CategoryTheory.Equivalence.sheafCongrPrecoherent")
- [Reflecting precoherence along a functor — `CategoryTheory.Functor.reflects_precoherent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Coherent/ReflectsPrecoherent.lean#L31 "CategoryTheory.Functor.reflects_precoherent")
- [A comparison equivalence for coherent sheaves — `CategoryTheory.coherentTopology.equivalence`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Coherent/SheafComparison.lean#L116 "CategoryTheory.coherentTopology.equivalence")
