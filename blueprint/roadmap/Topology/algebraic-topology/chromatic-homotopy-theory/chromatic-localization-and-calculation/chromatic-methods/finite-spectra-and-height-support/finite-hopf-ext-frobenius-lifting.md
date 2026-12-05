# Frobenius powers lift across finite Hopf-algebra restriction

For finite-dimensional connected graded cocommutative Hopf algebras B⊂C over a field k of
characteristic p>0, every homogeneous b∈Ext_B(k,k) has a p^N-th power in the image of
Ext_C(k,k)→Ext_B(k,k), for some N≥0.

## Proof sketch

Refine B⊂C into a finite series of normal Hopf inclusions. At each step a Frobenius
power becomes invariant under the quotient action, hence lies on the edge of its
Lyndon–Hochschild–Serre spectral sequence. Noetherian finite-generation makes that
spectral sequence terminate; the derivation rule makes a further Frobenius power
permanent. Its edge representative lifts the required power. Compose the finite sequence
of lifts.

## Depends on

- [A finite connected graded cocommutative Hopf algebra](../../../../../../Algebra/associative-algebras/hopf-and-monoid-algebras/graded-hopf-algebras/finite-connected-graded-cocommutative-hopf-algebra.md)
- [Graded Ext for Hopf modules](../../../../../../Algebra/associative-algebras/hopf-and-monoid-algebras/graded-hopf-algebras/graded-hopf-ext.md)

## Proof depends on

- [Frobenius powers become invariant under a finite Hopf action](finite-hopf-frobenius-invariants.md)
- [A finite Hopf inclusion has a one-generator normal refinement](finite-hopf-normal-series.md)
- [Finite Hopf Lyndon–Hochschild–Serre spectral sequences are Noetherian](finite-hopf-lhs-finite-generation.md)

## Sources

- M. J. Hopkins and J. H. Smith, Nilpotence and Stable Homotopy Theory II, Annals of Mathematics 148 (1998), 1–49 — [checked edition](https://doi.org/10.2307/120991), Theorem 4.13, p. 28, with the proof in Appendix A, pp. 43–49.
