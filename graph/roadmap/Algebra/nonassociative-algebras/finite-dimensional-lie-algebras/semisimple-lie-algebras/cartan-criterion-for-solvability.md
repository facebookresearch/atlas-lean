# Cartan's criterion for solvability

Let $k$ be a field of characteristic $0$ and $\mathfrak g$ a finite-dimensional Lie algebra over $k$, with Killing form $K(x, y) = \operatorname{tr}(\operatorname{ad} x \circ \operatorname{ad} y)$, where $\operatorname{ad} x \colon \mathfrak g \to \mathfrak g$ is $z \mapsto [x, z]$. Let $[\mathfrak g, \mathfrak g]$ be the subspace of $\mathfrak g$ spanned by all brackets $[x, y]$. Then $\mathfrak g$ is solvable if and only if $[\mathfrak g, \mathfrak g]$ lies in the kernel of $K$, that is, $K(x, y) = 0$ for all $x \in [\mathfrak g, \mathfrak g]$ and all $y \in \mathfrak g$.

## Depends on

- [Killing form of a Lie algebra](../../killing-form.md)
- [Solvable Lie algebra](../solvable-and-nilpotent-lie-algebras/solvable-lie-algebra.md)
- [Field](../../../rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra.md)

## Proof depends on

- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md), for the reduction to an algebraically closed field
- [The image of a solvable Lie algebra under a surjective homomorphism is solvable](../solvable-and-nilpotent-lie-algebras/solvable-image.md)
- [Center of a Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra-center.md), the kernel of the adjoint representation
- [Quotient of a Lie algebra by an ideal](../solvable-and-nilpotent-lie-algebras/quotient-lie-algebra.md), for the faithful action of the quotient by the center
- [An extension of a solvable Lie algebra by a solvable ideal is solvable](../solvable-and-nilpotent-lie-algebras/solvable-extension.md), to lift solvability from the quotient by the center
- [Lie's theorem: a solvable Lie algebra acts by upper triangular matrices](../solvable-and-nilpotent-lie-algebras/lie-theorem-upper-triangular.md)
- [Engel's theorem: nilpotent operators are simultaneously strictly upper triangular](../solvable-and-nilpotent-lie-algebras/engel-strictly-upper-triangular.md)

## Expansion

Attach the linear trace criterion for a Lie algebra of endomorphisms, applied to the adjoint image in Elduque, Chapter 2, §1, Proposition 1.11 and the proof of Theorem 1.12, p. 21.

## Sources

Source: A. Elduque, [*Lie algebras: Course Notes*](https://personal.unizar.es/elduque/files/LAElduque.pdf), Chapter 2, §1, p. 17 (finite-dimensional convention); Proposition 1.11 and Theorem 1.12 with their proofs, p. 21 (the linear trace criterion and the adjoint criterion over a characteristic-zero field); p. 22 (the Killing form).

Source: D. Burde, *Lie algebras and representation theory*, 2021 lecture notes, §2.2, Proposition 2.2.9 and proof, pp. 43–44; Corollary 2.2.10 and proof, p. 44.

## Remarks

J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, Chapter I, Proposition 4.12, p. 43, states the "if" direction: a finite-dimensional Lie algebra over a field of characteristic $0$ whose Killing form vanishes on $\mathfrak g \times [\mathfrak g, \mathfrak g]$ is solvable, in particular one whose Killing form is zero. A version for Lie algebras of endomorphisms is [Cartan's trace criterion for a Lie algebra of endomorphisms](trace-criterion-for-linear-lie-algebras.md).

Mathlib proves the "if" direction more generally, for a Lie algebra $L$ over an integral domain of characteristic $0$ that is free and Noetherian as a module: if its Killing form vanishes on all pairs $(x, y)$ with $x \in L$ and $y \in [L, L]$, then $L$ is solvable ([LieAlgebra.isSolvable_of_killingForm_apply_lie_eq_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/CartanCriterion.lean#L234 "LieAlgebra.isSolvable_of_killingForm_apply_lie_eq_zero")).
