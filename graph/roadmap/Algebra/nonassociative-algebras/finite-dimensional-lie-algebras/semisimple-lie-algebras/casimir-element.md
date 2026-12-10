# The Casimir element of a nondegenerate invariant form

Let $k$ be a field, $\mathfrak g$ a semisimple Lie algebra over $k$ of finite dimension $n$, and $U(\mathfrak g)$ its universal enveloping algebra, in which we write $x$ also for the image of $x \in \mathfrak g$. Let $\beta \colon \mathfrak g \times \mathfrak g \to k$ be a symmetric bilinear form that is nondegenerate (the only $x$ with $\beta(x, y) = 0$ for all $y$ is $x = 0$) and invariant: $\beta([x, y], z) = \beta(x, [y, z])$ for all $x, y, z \in \mathfrak g$. Let $e_1, \dots, e_n$ be a basis of $\mathfrak g$ and $e_1', \dots, e_n'$ the dual basis for $\beta$, so that $\beta(e_i, e_j') = \delta_{ij}$. Then the element

$$
c = \sum_{i=1}^{n} e_i e_i' \in U(\mathfrak g)
$$

does not depend on the choice of the basis $e_1, \dots, e_n$, and it lies in the centre of $U(\mathfrak g)$.

## Depends on

- [Semisimple Lie algebra](semisimple-lie-algebra.md)
- [Universal enveloping algebra of a Lie algebra](../../universal-enveloping-algebra.md)
- [Field](../../../rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra.md)
- [Dual basis with respect to a perfect pairing](../../../../LinearAlgebra/linear-maps-and-duality/dual-bases-of-perfect-pairings/dual-basis.md)

## Expansion

Attach the finite-dimensional tensor–endomorphism identification that sends the tensor of a basis and its dual, summed over the basis, to the identity (Milne, equation (37), p. 51).

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>: Chapter I, §5, subsection "Casimir operators", the setting on p. 50 and Proposition 5.17 with its proof, p. 51; invariant forms are symmetric by the definition on p. 41.

## Remarks

Section 5 assumes finite dimension over a field (p. 46); in the Casimir subsection Milne assumes semisimplicity and supplies the nondegenerate invariant form (pp. 50–51). In the notes after his Proposition 5.18 (p. 52) he adds that for a semisimple Lie algebra the name Casimir element usually refers to the element obtained from the Killing form. P. Etingof, *Lie groups and Lie algebras*, lecture notes, arXiv:2201.09397v6 (2026), <https://arxiv.org/abs/2201.09397v6>, §18.3, pp. 91–92, works over an algebraically closed field of characteristic zero and defines the same quadratic Casimir element from an invariant inner product, for example the Killing form, and notes that it is independent of the basis and central.

A related element is the Casimir operator of a representation: [The Casimir operator of a faithful representation](casimir-operator.md).
