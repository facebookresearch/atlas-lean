# Skew-Fredholm parity is invariant under real module homotopies

For a real Kasparov (R,C([0,1],Cl_(0,1)))-cycle, the parity of the kernel of its associated real skew-adjoint Fredholm fibre operator is independent of the parameter.

## Proof sketch

Cl_(0,1) is C as a real coefficient algebra with conjugation grading. Its module is a complex Hilbert module, and its grading Gamma is conjugate-linear. Take the real C([0,1],R)-module with the real part of that pairing; its norm is unchanged. Each complex rank-one map is the sum of the two real rank-one maps theta_R(x,y)+theta_R(ix,iy), so compact complex defects are real compact defects. Make F self-adjoint; on Gamma-fixed fibres G=−iF is real skew-adjoint. A local compact spectral cutoff for F² has a finite bundle range preserved by Gamma. Its fixed real subbundle has locally constant rank, and on the finite range the nonzero part of a real skew-adjoint map has even rank. Thus dim_R ker G modulo2 equals that locally constant finite rank modulo2. Connectedness proves the assertion.

## Depends on

- [Zero-degree Kasparov groups over graded real C*-algebras](../../real-kasparov-group.md)
- [Real graded Clifford C*-algebras with signed generators](../clifford-algebras-and-morita-theory/real-graded-clifford-algebras.md)

## Proof depends on

- [Compact module operators have continuous fibre norms](compact-module-fibre-norm-continuity.md)
- [A compact module projection has a finite vector bundle range](compact-module-projection-finite-bundle.md)
- [Continuous functional calculus in a real C*-algebra](../hilbert-modules-and-complexification/real-continuous-functional-calculus.md)
- [Real adjointable operators as fixed complex operators](../hilbert-modules-and-complexification/real-adjointable-complexification.md)

## Sources

- M. F. Atiyah and I. M. Singer, Index theory for skew-adjoint Fredholm operators, Publications Mathématiques de l’IHÉS37 (1969),5–26; published original NUMDAM scan — [source edition](https://www.numdam.org/item/PMIHES_1969__37__5_0.pdf), Proposition5.1 and its k=1 parity case, printed pp.22–23.
- Jeffrey L. Boersema, Terry A. Loring and Efren Ruiz, Pictures of KK-theory for real C*-algebras and almost commuting matrices, Banach Journal of Mathematical Analysis 10 (2016), 27–47, DOI 10.1215/17358787-3163312; arXiv:1210.3133v2 — [source edition](https://arxiv.org/pdf/1210.3133v2), Definition2.1 graded real coefficient homotopies.
- Bruce Blackadar, K-Theory for Operator Algebras, second edition, MSRI Publications 5, Cambridge University Press, 1998; slightly corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/book6.pdf), §13.2 rank-one formula.
