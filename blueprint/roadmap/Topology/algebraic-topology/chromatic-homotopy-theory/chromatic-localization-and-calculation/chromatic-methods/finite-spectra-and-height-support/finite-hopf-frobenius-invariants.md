# Frobenius powers become invariant under a finite Hopf action

Let k be a field of characteristic p>0. If a finite-dimensional connected graded
cocommutative Hopf algebra A over k acts on a connected graded-commutative k-algebra R,
every element x∈R has some p^N-th power invariant under A. Here connected means R_i=0
for i<0 and R_0=k. If R is Noetherian, R is finite over its invariant subring.

## Proof sketch

Write the coaction as 1⊗x plus dual-Hopf augmentation-ideal coefficients. The
finite-dimensional connected dual Hopf algebra has nilpotent augmentation ideal, so a
sufficiently high Frobenius power kills all the extra coefficients. The Noetherian positive-degree ideal has finitely many homogeneous generators; degree
induction makes them algebra generators. Their invariant Frobenius powers then give
module finiteness over the invariant subring.

## Depends on

- [A connected graded Hopf-module algebra](../../../../../../Algebra/associative-algebras/hopf-and-monoid-algebras/graded-hopf-algebras/connected-graded-hopf-module-algebra.md)
- [Invariants of a graded Hopf-module](../../../../../../Algebra/associative-algebras/hopf-and-monoid-algebras/graded-hopf-algebras/graded-hopf-invariants.md)
- [Finitely generated modules over a Noetherian ring are Noetherian](../../../../../../RingTheory/noetherian-and-artinian-rings/finitely-generated-module-noetherian.md)

## Sources

- M. J. Hopkins and J. H. Smith, Nilpotence and Stable Homotopy Theory II, Annals of Mathematics 148 (1998), 1–49 — [checked edition](https://doi.org/10.2307/120991), Lemma A.8 and its coaction proof, p. 44.
