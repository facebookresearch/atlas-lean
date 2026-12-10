# Trace form of a representation of a Lie algebra

Let $R$ be a commutative ring, $L$ an $R$-Lie algebra, and $M$ an $L$-module with action $\rho(x)$ on $M$. Its *trace form* is the $R$-bilinear form

$$
B_M(x,y)=\operatorname{tr}_R\bigl(\rho(x)\circ\rho(y)\bigr),\qquad x,y\in L.
$$

Here the trace is computed in a finite basis of $M$ over $R$ when one exists, and is zero otherwise.

## Sources

- P. Etingof, *Lie groups and Lie algebras*, lecture notes, arXiv:2201.09397v6 (2026), <https://arxiv.org/abs/2201.09397v6>: §16.2, Example 16.11, p. 84 (the form $B_V$ of a finite-dimensional representation, for a finite-dimensional Lie algebra over a field, the setting of §16.1, p. 81).
- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>: Chapter I, §4, subsection "Trace forms", p. 41, where it is defined under that section's convention of finite-dimensional Lie algebras and representations over a field of characteristic $0$ (p. 40).

## Remarks

For the finite-dimensional field case see Etingof, Example 16.11, p. 84, and Milne, Chapter I, §4, p. 41 (in characteristic zero). See [Invariance of trace forms and of the Killing form](../../killing-form-associative.md) for invariance (Milne, Lemma 4.7, p. 41), and [Killing form of a Lie algebra](../../killing-form.md) for the adjoint case (Milne, p. 42; Etingof, Definition 16.17, p. 85).

Mathlib defines the trace form of a Lie module over any commutative ring, with the trace of an endomorphism taken to be $0$ when the module has no finite basis: [LieModule.traceForm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/TraceForm.lean#L55 "LieModule.traceForm").
