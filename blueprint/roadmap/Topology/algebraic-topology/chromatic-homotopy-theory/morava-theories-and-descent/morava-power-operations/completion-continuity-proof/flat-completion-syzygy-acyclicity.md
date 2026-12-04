# Flat completion preserves the residue resolution homology

Let N be an ordinary flat R-module under the same regular local hypotheses. Choose a finite free resolution F_•→R/m and its syzygies K_0=R/m and 0→K_i→F_(i-1)→K_(i-1)→0. Then L_s(K_i⊗N)=0 for every s>0 and i≥0, and the completed complex L0(F_•⊗N) has no homology in positive degrees.

## Proof sketch

Tensor each syzygy sequence with flat N. Every F_i⊗N is flat, so its higher derived completion vanishes by the existing flat-completion theorem. The base K_0⊗N is annihilated by m and already complete, hence acyclic for higher derived completion. In the long exact derived-completion sequence, L_(s+1)(K_(i-1)⊗N)≅L_s(K_i⊗N) for s>0 and the L1 term controls injectivity of L0(K_i⊗N)→L0(F_(i-1)⊗N). Induction gives exact completed syzygy sequences and the homology assertion.

## Depends on

- [derived maximal ideal completion](../module-completion-and-freeness/derived-maximal-ideal-completion.md)
- [module](../../../../../../Algebra/modules/module.md)

## Proof depends on

- [derived completion flat and finite](../module-completion-and-freeness/derived-completion-flat-and-finite.md)
- [l zero complete module reflection](../module-completion-and-freeness/l-zero-complete-module-reflection.md)

## Expansion

Finite free residue resolution and long exact derived-completion sequence in the stated regular local model. The source gives the dimension-shifting proof. Reuse actual regular-sequence/Koszul and derived-functor exact-sequence constructors; do not infer a finite-rank resolution for arbitrary modules.

## Sources

- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, Algebraic & Geometric Topology 15 (2015), 2065–2131, DOI 10.2140/agt.2015.15.2065. — [checked edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Proposition A.15 proof, p.2123, printed finite-free resolution and dimension-shifting argument.
