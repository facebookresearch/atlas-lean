# Quasi-isomorphisms of K-injective complexes

A quasi-isomorphism between K-injective complexes is a chain homotopy equivalence. In
particular any K-injective replacement is homotopy equivalent to a termwise-injective
K-injective replacement.

## Proof sketch

The cone is K-injective because Hom from an acyclic complex preserves its cone triangle,
and is acyclic by quasi-isomorphism. Its identity is a boundary, so it is contractible.
A contractible cone makes the original map a homotopy equivalence. For any given
K-injective I, apply functorial fibrant replacement to I itself: I→J(I) is a
quasi-isomorphism between K-injectives, and J(I) is termwise injective. Composing the
original augmentation with this natural map gives the required stronger replacement.

## Depends on

- [Functorial unbounded injective replacement](functorial-injective-fibrant-replacement.md)

## Sources

- Beke, “Sheafifiable homotopy model categories, ” Mathematical Proceedings of the Cambridge Philosophical Society 129 (2000), 447–473 — [checked edition](https://doi.org/10.1017/S0305004100004722), Proposition 3.13 injective model, with the explicit acyclic-cone characterization.
- Mazza–Voevodsky–Weibel, Lecture Notes on Motivic Cohomology, Clay Mathematics Monographs 2 (2006) — [checked edition](https://www.claymath.org/library/monographs/cmim02c.pdf), Lecture 10, computation of derived morphisms by K-injective replacements.
