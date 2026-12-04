# Finite-spectrum B(n) homology and K(n) base change

For finite p-local F, B(n)_*F is free over B(n)_*, and base change
B(n)_*F⊗_(B(n)_*)K(n)_*→K(n)_*F is an isomorphism. A K(n) basis lifts to a B(n) basis.

## Proof sketch

The finite-complex proof route uses the P(n) operations, their reduction and lifting, and a sphere-cofiber induction. Supply those comparisons in the selected spectral model, prove finite-spectrum freeness and natural base change, and establish the natural-morphism surjectivity needed by the B(n)/K(n) Bousfield comparison. The operation and finite-comodule arguments remain explicit proof inputs.

## Depends on

- [The BP height-quotient spectrum P(n)](../chromatic-comparison-lemmas/chromatic-layers-and-coefficients/bp-height-quotient-spectrum.md)
- [Morava K-theory](../../../morava-k-theory.md)

## Proof depends on

- [Finite CW B(n)-to-K(n) base change is natural](../../../nilpotence-and-periodicity/finite-source-and-height-support/b-n-proof-suppliers/stable-model-and-finite-homology/finite-cw-natural-b-to-k-base-change.md)
- [Natural finite-spectrum K(n) surjectivity implies B(n) surjectivity](../../../nilpotence-and-periodicity/finite-source-and-height-support/b-n-proof-suppliers/periodic-module-algebra/finite-natural-k-surjectivity-implies-b-surjectivity.md)
- [Finite B(n) homology admits a homogeneous free basis](../../../nilpotence-and-periodicity/finite-source-and-height-support/b-n-proof-suppliers/graded-laurent-and-equivariance/all-height-b-homology-homogeneous-free.md)
- [A prescribed homogeneous K(n) basis has some homogeneous B(n) basis lift](../../../nilpotence-and-periodicity/finite-source-and-height-support/b-n-proof-suppliers/graded-laurent-and-equivariance/graded-section-prescribed-basis-some-lift.md)

## Expansion

Prove the full statement, including existence of a compatible B(n) basis and the comparison for actual finite-spectrum maps. Johnson–Wilson Lemma 3.5(c) states a stronger arbitrary-lift assertion. At p=2 and n=1, the homogeneous degree-zero element $b=1+v_2v_1^{-3}$ in $\mathbb F_2[v_1^{\pm1},v_2,v_3,\ldots]$ maps to the basis element 1 in $K(1)_*$, but is not a unit: specializing $v_1=v_2=1$ and all higher generators to zero sends b to zero. Thus this chosen lift is not a rank-one B(n) basis. The stated existence assertion and finite natural-map comparison require their own operation or comodule proof; the stronger literal clause does not close them.

## Sources

- D. C. Ravenel, *Localization with respect to certain periodic homology theories*, American Journal of Mathematics 106 (1984), 351–414 — [checked journal source](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mypapers/loc.pdf), Theorem 2.1(a) and its finite-fiber comparison proof, printed p. 361.
- D. C. Johnson and W. S. Wilson, *BP Operations and Morava’s Extraordinary K-Theories*, Mathematische Zeitschrift 144 (1975), 55–75 — [checked journal source](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/jw-morava.pdf), Theorem 3.1, printed p. 64; Lemmas 3.3 and 3.5 with proofs, printed pp. 64–66; operations and their lifting in §§1–2. The arbitrary-lift clause in Lemma 3.5(c) is subject to the explicit counterexample above.
