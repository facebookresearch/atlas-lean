# Finite Hopf Lyndon–Hochschild–Serre spectral sequences are Noetherian

For a normal finite connected graded Hopf inclusion B⊂C and a Noetherian
graded-commutative C-algebra R, the LHS spectral sequence
Ext_(C//B)(k,Ext_B(k,R))⇒Ext_C(k,R) consists of finite modules over a fixed Noetherian
algebra of permanent cycles. In particular it terminates and a uniform Frobenius power
of every E_2 class is permanent.

## Proof sketch

Reduce the coefficient algebra to its invariant subring by Frobenius finiteness. The
central one-generator case is computed by its alternating free resolution. Induct on
Hopf dimension along the normal refinement; finite coefficient-change preserves finite
cohomology modules. The image algebra of Frobenius powers in the restriction edge is
invariant and finite, supplying the permanent-cycle Noetherian ring. Apply termination
and the derivation rule.

## Depends on

## Proof depends on

- [Frobenius powers become invariant under a finite Hopf action](finite-hopf-frobenius-invariants.md)
- [A finite Hopf inclusion has a one-generator normal refinement](finite-hopf-normal-series.md)
- [A Noetherian module spectral sequence terminates](../chromatic-module-categories/noetherian-module-spectral-sequence-termination.md)

## Sources

- M. J. Hopkins and J. H. Smith, Nilpotence and Stable Homotopy Theory II, Annals of Mathematics 148 (1998), 1–49 — [checked edition](https://doi.org/10.2307/120991), Theorem A.4, Lemmas A.5/A.9/A.12/A.14 and Corollaries A.10/A.11 with proofs, pp.42–47.
