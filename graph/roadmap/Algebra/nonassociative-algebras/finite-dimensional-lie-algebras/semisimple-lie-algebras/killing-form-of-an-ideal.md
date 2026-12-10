# The Killing form of an ideal is the restriction of the Killing form

Let $R$ be a principal ideal domain, $L$ a Lie algebra that is free and finitely generated as an $R$-module, and $I$ a Lie ideal of $L$. The Killing form of $I$, computed from its own adjoint action, is the restriction to $I\times I$ of the Killing form of $L$: for $x,y\in I$, $\kappa_I(x,y)=\kappa_L(x,y)$.

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>: Chapter I, §4, Lemma 4.10 and its proof, p. 43, under the convention of that section that all Lie algebras are finite-dimensional over a field of characteristic $0$ (p. 40).

## Remarks

Milne proves the finite-dimensional characteristic-zero field case using [Trace is additive over an invariant subspace](../../../../LinearAlgebra/linear-maps-and-duality/trace-on-invariant-subspaces/trace-eq-trace-restrict-add-trace-map-q.md): the induced operator on the quotient is zero. P. Etingof, *Lie groups and Lie algebras*, lecture notes, arXiv:2201.09397v6 (2026), <https://arxiv.org/abs/2201.09397v6>, uses the same fact in the proof of Theorem 17.4, p. 88.

Mathlib proves it for a Lie algebra over a principal ideal domain that is free and finitely generated as a module: [LieIdeal.killingForm_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/TraceForm.lean#L416 "LieIdeal.killingForm_eq").
