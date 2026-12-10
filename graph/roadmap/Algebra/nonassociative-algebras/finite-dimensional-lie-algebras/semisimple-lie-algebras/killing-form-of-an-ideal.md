# The Killing form of an ideal is the restriction of the Killing form

Let $k$ be a field of characteristic $0$, $\mathfrak g$ a finite-dimensional Lie algebra over $k$ with Killing form $\kappa_{\mathfrak g}(x, y) = \operatorname{tr}_{\mathfrak g}(\operatorname{ad} x \circ \operatorname{ad} y)$, and $\mathfrak a$ an ideal of $\mathfrak g$, with Killing form $\kappa_{\mathfrak a}(x, y) = \operatorname{tr}_{\mathfrak a}(\operatorname{ad}_{\mathfrak a} x \circ \operatorname{ad}_{\mathfrak a} y)$ as a Lie algebra in its own right, where $\operatorname{ad}_{\mathfrak a} x \colon \mathfrak a \to \mathfrak a$ is $z \mapsto [x, z]$. Then $\kappa_{\mathfrak g}(x, y) = \kappa_{\mathfrak a}(x, y)$ for all $x, y \in \mathfrak a$.

## Depends on

- [Killing form of a Lie algebra](../../killing-form.md)
- [Ideal of a Lie algebra](../../lie-algebra-ideal.md)
- [Field](../../../rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra.md)

## Proof depends on

- [Trace is additive over an invariant subspace](../../../../LinearAlgebra/linear-maps-and-duality/trace-on-invariant-subspaces/trace-eq-trace-restrict-add-trace-map-q.md)

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>: Chapter I, §4, Lemma 4.10 and its proof, p. 43, under the convention of that section that all Lie algebras are finite-dimensional over a field of characteristic $0$ (p. 40).

## Remarks

P. Etingof, *Lie groups and Lie algebras*, lecture notes, arXiv:2201.09397v6 (2026), <https://arxiv.org/abs/2201.09397v6>, uses the same fact in the proof of Theorem 17.4, p. 88.

Mathlib proves it for a Lie algebra over a principal ideal domain that is free and finitely generated as a module: [LieIdeal.killingForm_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/TraceForm.lean#L416 "LieIdeal.killingForm_eq").
