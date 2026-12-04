# Real scalar index is invariant under module homotopies

For a real Kasparov (R,C([0,1],R))-cycle, the real Fredholm index of its scalar fibre cycle is independent of the evaluation parameter. If the real scalar representation additionally carries a commuting orthogonal complex structure, the corresponding complex Fredholm index is also independent of the parameter.

## Proof sketch

Restrict to the essential scalar action and replace F by its self-adjoint part. The defect F²−1 is compact. Near any parameter t0 choose a small positive spectral cutoff below a gap in the fibre spectrum of F². Continuity of norms of continuous functions of its compact defect makes the gap persist locally, so this cutoff becomes a compact even projection p on the restricted coefficient interval. Its range is a finite bundle with locally constant even/odd ranks. On its complement F is invertible and odd; its nonzero finite spectral part also pairs the two gradings. The fibre index is therefore rank(p_even)−rank(p_odd), locally constant. For a commuting complex structure the same ranks are counted over C. Connectedness of the interval makes the index constant. No norm-continuity of the full adjointable multiplier field is asserted.

## Depends on

- [Zero-degree Kasparov groups over graded real C*-algebras](../../real-kasparov-group.md)

## Proof depends on

- [Compact module operators have continuous fibre norms](compact-module-fibre-norm-continuity.md)
- [A compact module projection has a finite vector bundle range](compact-module-projection-finite-bundle.md)
- [Continuous functional calculus in a real C*-algebra](../hilbert-modules-and-complexification/real-continuous-functional-calculus.md)
- [Real adjointable operators as fixed complex operators](../hilbert-modules-and-complexification/real-adjointable-complexification.md)

## Sources

- Jeffrey L. Boersema, Terry A. Loring and Efren Ruiz, Pictures of KK-theory for real C*-algebras and almost commuting matrices, Banach Journal of Mathematical Analysis 10 (2016), 27–47, DOI 10.1215/17358787-3163312; arXiv:1210.3133v2 — [source edition](https://arxiv.org/pdf/1210.3133v2), Definition2.1(iv), coefficient-module homotopies.
- M. F. Atiyah and I. M. Singer, Index theory for skew-adjoint Fredholm operators, Publications Mathématiques de l’IHÉS37 (1969),5–26; published original NUMDAM scan — [source edition](https://www.numdam.org/item/PMIHES_1969__37__5_0.pdf), Proposition5.1, finite spectral-kernel comparison, printed pp.22–23.
- Bruce Blackadar, K-Theory for Operator Algebras, second edition, MSRI Publications 5, Cambridge University Press, 1998; slightly corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/book6.pdf), §13.2 compact module calculus and §17.3 scalar index convention.
