# Finite and unrestricted implication coincide for functional dependencies and for inclusion dependencies

Fix a countably infinite value domain. On any one finite schema $S$, [finite implication](../dependencies-and-the-chase/finitely-implies.md) and [unrestricted implication](../dependencies-and-the-chase/implies.md) use the same [satisfaction relation](../dependencies-and-the-chase/holds-in-2.md) for [schema dependencies](../dependencies-and-the-chase/dependency.md). For every $S$, every set $F$ of FDs on $S$ and every FD $\sigma$ on $S$, $F\models_{\rm fin}\sigma$ if and only if $F\models_{\rm unr}\sigma$. The same equivalence holds for every $S$ when all the hypotheses and the conclusion are INDs.

## Proof outline

Unrestricted implication always gives finite implication. For the converse for FDs, collect the hypotheses on the conclusion's relation; its finite attribute set admits only finitely many distinct FDs. Embed the two Boolean values in the value domain and leave the other relations empty: any Boolean counterexample with at most two rows then gives a finite database counterexample. In its absence the two-tuple completeness theorem yields an Armstrong derivation, hence unrestricted validity. For INDs, finite completeness gives a derivation by IND1–IND3, each sound on arbitrary instances.

## Depends on

- [Relational schema](../dependencies-and-the-chase/relational-schema.md)
- [Functional and inclusion dependencies on a schema](../dependencies-and-the-chase/dependency.md)
- [Satisfaction of a schema dependency](../dependencies-and-the-chase/holds-in-2.md)
- [Finite implication of dependencies](../dependencies-and-the-chase/finitely-implies.md)
- [Unrestricted implication of dependencies](../dependencies-and-the-chase/implies.md)

## Proof depends on

- [Unrestricted implication gives finite implication](../dependencies-and-the-chase/finitely-implies-of-implies.md)
- [Completeness of Armstrong's axioms, two-tuple form](../functional-dependencies/derives-of-forall-two-tuple.md)
- [Armstrong's theorem](../functional-dependencies/derives-iff-entails.md)
- [Finite completeness of the inclusion dependency rules](../dependencies-and-the-chase/implication-proofs/finite-ind-completeness.md)
- [Reflexivity of projection inclusion](../dependencies-and-the-chase/holds-in-refl.md)
- [Projection and permutation of an inclusion dependency](../dependencies-and-the-chase/implication-proofs/projection-and-permutation.md)
- [Transitivity of projection inclusion](../dependencies-and-the-chase/holds-in-trans.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, [*Foundations of Databases*](https://webdam.di.ens.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995. Theorem 9.2.3 gives pure coincidence; it also covers join dependencies, which this page leaves out. For FDs alone the two-tuple argument also follows the completeness proof of Theorem 8.2.11; the book's proof of 9.2.3 invokes the tableau theorem 8.4.12 to cover join dependencies as well.
