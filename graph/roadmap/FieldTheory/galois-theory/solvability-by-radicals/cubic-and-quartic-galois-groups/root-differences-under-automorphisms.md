# Galois automorphisms and the product of root differences

Let $f\in F[X]$ be monic and separable of degree $n$ over a field $F$. Order its roots $r_1,\ldots,r_n$ in a splitting field $S$, and put $v=\prod_{i<j}(r_i-r_j)$ and $D=v^2$. If $\sigma\in\operatorname{Gal}(S/F)$ induces the permutation $\pi$ on the ordered roots, then

$$
\sigma(v)=\operatorname{sgn}(\pi)\,v,\qquad \sigma(D)=D.
$$

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Every polynomial over a field has a splitting field](../../../extensions-and-closure/splitting-field-existence.md)
- [Separable extension](../../../extensions-and-closure/separable-extension.md)
- [Galois group of a polynomial](galois-group-of-a-polynomial.md)
- [Alternating group on a finite set](../../../../GroupTheory/permutation-groups/symmetric-groups/alternating-group.md)

## Proof depends on

- [Symmetric group: the group of permutations of a set](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)
- [A group action is a homomorphism to the symmetric group](../../../../GroupTheory/permutation-groups/group-actions/action-as-homomorphism-to-symmetric-group.md)

## Related results

- [The Galois group acts faithfully on the roots](https://github.com/facebookresearch/atlas-lean/blob/4e8d884b29d6df2ee5a1aa4102bc4f6e56eb01b2/graph/roadmap/FieldTheory/galois-theory/galois-correspondence-and-fixed-fields/faithful-permutation-of-roots.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 4, discriminant convention and Proposition 4.1(a)–(b), p. 47.
