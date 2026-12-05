# Simplicial cochains and the cohomology of geometric realization

For every simplicial set K, the characteristic-simplex map K→Sing|K| induces a natural isomorphism H*(|K|;Q)→H*(C^*(K;Q)) of graded algebras.

## Proof sketch

The characteristic-simplex map induces a quasi-isomorphism of two nonnegative rational chain complexes of projectives. Applying contravariant Hom into $\mathbb Q$ induces a cohomology isomorphism. The additive and rational-linear Hom complexes have the same underlying groups and differentials. Evaluation on the simplex basis identifies the induced map with $\eta^*$, and naturality under front and back faces makes it preserve the cup product and unit.

## Depends on

- [Rational simplicial cochains with the front-back product](../cochains-and-integration/simplicial-rational-cochain-algebra.md)

## Proof depends on

- [Characteristic simplices compare simplicial and singular chains](../geometric-comparison/characteristic-simplex-chain-comparison.md)
- [Pullbacks of simplicial cochain algebras](../cochains-and-integration/simplicial-cochain-pullback.md)
- [Hom Cochain Complex Functor map quasi Iso of projective](../../../../../../../CategoryTheory/homological-algebra/cochain-pairings-and-coefficient-comparisons/hom-cochains-of-quasi-isomorphic-projective-chai/hom-cochain-complex-functor-map-quasi-is.md)
- [The exact bridge from linear Hom to additive Hom cochains](../native-cochain-dictionaries/linear-additive-hom-cochain-forget-dictionary.md)
- [Rational linear Hom cochains are all simplex functions](../native-cochain-dictionaries/rational-linear-hom-function-dictionary.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), §7, Theorem7.1 and the semisimplicial example, pp296–299.
- Allen Hatcher, *Algebraic Topology*, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §2.2, Lemma 2.34 and Theorem 2.35, pp. 137–140, for the CW skeletal homology step; §3.2, pp. 206–207, especially Lemma 3.6, for the front–back cup formula and its compatibility with the coboundary.
