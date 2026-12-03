# The native realization comparison is bijective

For a perfect field and the canonical native transfer/Tate, reduced-free and Dold–Kan
data, let I be any K-injective replacement and M the source-normalized localization
comparison. For every pointed simplicial sheaf X, p,q∈Z and coefficient module A, M
identifies Hom_H(X,K(p,q,A)) with Hom_D(NZtilde X,A(q)[p]).

## Proof sketch

First use termwise-injective I to compute maps into the fibrant Dold–Kan realization by
the reduced-free adjunction; all X are cofibrant. This proves the fixed evaluation map
is a bijection. For arbitrary K-injective I, compare to a termwise-injective replacement
by a chain homotopy equivalence; good truncation/Dold–Kan preserve this equivalence.
Since the comparison agrees on literal maps and maps into the fibrant representative are
represented by literal maps, any source-normalized descended M is the same bijection.

## Depends on

- [The native localization comparison](native-localization-comparison.md)

## Proof depends on

- [Motivic fibrancy of Eilenberg–MacLane objects](motivic-eilenberg-maclane-fibrancy.md)
- [Quasi-isomorphisms of K-injective complexes](../../../../CategoryTheory/homological-algebra/unbounded-injective-complexes/k-injective-quasi-isomorphism-homotopy-equivalence.md)

## Sources

- Voevodsky, “Reduced power operations in motivic cohomology,” Publications Mathématiques de l’IHÉS 98 (2003), 1–57 — [checked edition](https://www.numdam.org/item/PMIHES_2003__98__1_0.pdf), §2, equation(2.9) and proof of Theorem2.4.
- Mazza–Voevodsky–Weibel, Lecture Notes on Motivic Cohomology, Clay Mathematics Monographs 2 (2006) — [checked edition](https://www.claymath.org/library/monographs/cmim02c.pdf), Lecture10 derived morphisms; Proposition14.16 for the transfer realization.
