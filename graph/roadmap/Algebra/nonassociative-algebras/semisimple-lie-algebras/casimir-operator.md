# The Casimir operator of a faithful representation

Let $k$ be a field of characteristic $0$, $\mathfrak g$ a semisimple Lie algebra over $k$ of finite dimension $n$, and $\rho \colon \mathfrak g \to \mathfrak{gl}(V)$ a faithful representation on a finite-dimensional vector space $V$ over $k$. Its trace form $B_V(x, y) = \operatorname{tr}_V(\rho(x) \circ \rho(y))$ is nondegenerate. Let $e_1, \dots, e_n$ be a basis of $\mathfrak g$ and $e_1', \dots, e_n'$ the dual basis for $B_V$, so that $B_V(e_i, e_j') = \delta_{ij}$, and let

$$
c_V = \sum_{i=1}^{n} \rho(e_i) \circ \rho(e_i') \colon V \to V
$$

be the *Casimir operator* of $(V, \rho)$. Then:

1. $c_V$ depends only on $(V, \rho)$, not on the choice of the basis $e_1, \dots, e_n$;
2. $c_V$ is a homomorphism of $\mathfrak g$-modules: $c_V \circ \rho(x) = \rho(x) \circ c_V$ for all $x \in \mathfrak g$;
3. $\operatorname{tr}_V(c_V) = n = \dim \mathfrak g$.

## Depends on

- [Semisimple Lie algebra](semisimple-lie-algebra.md)
- [Trace form of a representation of a Lie algebra](trace-form.md)
- [The trace form of a faithful representation of a semisimple Lie algebra is nondegenerate](faithful-trace-form-nondegenerate.md)

## Proof depends on

- [Invariance of trace forms and of the Killing form](../killing-form-associative.md)
- [The Casimir element of a nondegenerate invariant form](casimir-element.md)

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>: Chapter I, §5, the definition (38) of the Casimir operator, p. 51, and Proposition 5.18 with its proof, p. 52, in the setting of the subsection "Casimir operators", p. 50; semisimplicity is defined in §4 under that section's convention of a base field of characteristic $0$ (p. 40).

## Remarks

Milne notes after Proposition 5.18 (p. 52) that, by item 3, $c_V$ is an automorphism of the $\mathfrak g$-module $V$ when $V$ is simple and $n \ne 0$ in $k$. P. Etingof, *Lie groups and Lie algebras*, lecture notes, arXiv:2201.09397v6 (2026), <https://arxiv.org/abs/2201.09397v6>, makes the trace computation of item 3 in the proof of Lemma 18.6, pp. 92–93.
