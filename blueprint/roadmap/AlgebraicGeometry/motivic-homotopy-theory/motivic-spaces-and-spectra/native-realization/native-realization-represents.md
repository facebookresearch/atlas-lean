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

- Voevodsky, “Reduced power operations in motivic cohomology, ” Publications Mathématiques de l’IHÉS 98 (2003), 1–57 — [checked edition](https://www.numdam.org/item/PMIHES_2003__98__1_0.pdf), §2, equation (2.9) and proof of Theorem 2.4.
- Mazza–Voevodsky–Weibel, Lecture Notes on Motivic Cohomology, Clay Mathematics Monographs 2 (2006) — [checked edition](https://www.claymath.org/library/monographs/cmim02c.pdf), Lecture 10 derived morphisms; Proposition 14.16 for the transfer realization.

## Expansion

Construct a functorial termwise-injective K-injective representative for the relevant
Grothendieck category of coefficient sheaves, together with a monomorphic
quasi-isomorphism from the given complex. For an arbitrary K-injective $I$, apply
that construction to $I$ itself and prove that the resulting map $I\to J(I)$ is a
chain homotopy equivalence. Then prove compatibility with good truncation and the
Dold–Kan realization used in the comparison.

The unbounded injective-model construction requires Smith recognition, the
locally-presentable/Gabriel–Popescu comparison, a set generating monomorphisms, and
the homology-accessibility and solution-set arguments. The K-injective
quasi-isomorphism theorem supplies a homotopy equivalence once $J(I)$ exists; it
does not construct a termwise-injective representative. A bounded-below injective
model does not supply this arbitrary unbounded replacement. These construction
and proof packages remain to be expanded.
