# The balanced tensor complex over an arbitrary ring

Let R be a ring, M an integer-graded cochain complex of right R-modules, and N an
integer-graded cochain complex of left R-modules. Their balanced tensor complex is a
complex of abelian groups with

$$
(M\otimes_R N)^n=\bigoplus_{p+q=n}M^p\otimes_R N^q.
$$

The component tensor is the abelian-group tensor modulo the relations
`(m r) tensor n = m tensor (r n)`. On homogeneous elements of degree p in the first input,
the differential is

$$
d(m\otimes n)=d_M(m)\otimes n+(-1)^p m\otimes d_N(n).
$$

R-linearity of both differentials makes this well defined, and the two cross terms cancel
in the square of the differential. No commutativity or flatness of R is required for this
construction. Flatness or acyclicity conditions belong to the separate assertion that an
ordinary tensor complex computes a derived tensor product.

## Depends on

- [Modules over rings](../../../Algebra/modules/README.md)
- [Categories of modules](../../../Algebra/categories-of-algebraic-structures/modules/README.md)
- [Complexes and homology](README.md)

## Proof depends on

- [Balanced tensor functors on modules](../../../Algebra/categories-of-algebraic-structures/modules/balanced-tensor-functors-on-left-modules/README.md)

## Sources

- Henri Cartan and Samuel Eilenberg, *Homological Algebra*, Princeton University Press,
  1956, [book](https://doi.org/10.1515/9781400883844), Chapters IV and VI.
