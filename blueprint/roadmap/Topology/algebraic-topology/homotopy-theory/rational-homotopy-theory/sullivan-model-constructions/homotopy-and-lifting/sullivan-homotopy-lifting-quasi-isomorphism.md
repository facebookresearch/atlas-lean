# Lifting a positive Sullivan source up to homotopy

Let $M$ be a positive relative ordered free extension of $B$, let $r:A'\to A$ be a quasi-isomorphism of commutative rational cochain algebras, and let $f:M\to A$ have a specified base lift $v':B\to A'$ with $rv'=f|_B$. There is a cochain-algebra map $g:M\to A'$ extending $v'$ and a Sullivan homotopy $rg\simeq f$ relative to the base map. The target algebras may be integer cochain graded.

## Proof sketch

Start with the specified base lift and the common base homotopy. A quasi-isomorphism supplies the two cohomology conditions of the one-generator lifting step in every degree. Apply that step in source generator order, defining the image of each source and suspension generator. The equations make the resulting maps cochain-algebra maps. At unions each generator image is already defined and each algebra element uses finitely many generators, so the stage maps unite to the required lift and homotopy.

## Depends on

- [Integer-graded commutative cochain algebras](../algebra-and-generators/integer-graded-commutative-cochain-algebra.md)
- [Quasi-isomorphisms of homological complexes](../../../../../../CategoryTheory/homological-algebra/unbounded-injective-complexes/quasi-isomorphism-of-complexes.md)
- [Sullivan homotopy relative to the base](source-cochain-algebra-homotopy.md)

## Proof depends on

- [Lifting one positive generator up to homotopy](one-generator-homotopy-lifting.md)
- [An algebraic cylinder for a positive free extension](../cylinders-and-contractible-pairs/sullivan-algebraic-cylinder.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Proposition 3.5/Corollary 3.6 pp284–285, specialized to untwisted relative stages.
