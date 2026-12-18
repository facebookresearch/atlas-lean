# The balanced tensor complex over an arbitrary ring

Let R be a ring, M an integer-graded cochain complex of right R-modules, and N an
integer-graded cochain complex of left R-modules. Their balanced tensor complex is a
complex of abelian groups with

$$
(M\otimes_R N)^n=\bigoplus_{p+q=n}M^p\otimes_R N^q.
$$

The component tensor is the abelian-group tensor modulo the relations
$(mr)\otimes n=m\otimes(rn)$. On homogeneous elements of degree p in the first input,
the differential is

$$
d(m\otimes n)=d_M(m)\otimes n+(-1)^p m\otimes d_N(n).
$$

R-linearity of both differentials makes this well defined, and the two cross terms cancel
in the square of the differential. No commutativity or flatness of R is required for this
construction. Flatness or acyclicity conditions belong to the separate assertion that an
ordinary tensor complex computes a derived tensor product.

## Expansion

Statement prerequisites:

- [Modules over a semiring](../../../Algebra/modules/module.md)
- [Cochain complexes](cochain-complex.md)
- [The balanced tensor functor](../../../Algebra/categories-of-algebraic-structures/modules/tensor-products-and-hom-functors/balanced-tensor-functors-on-left-modules/functor.md)

## Sources

- Henri Cartan and Samuel Eilenberg, *Homological Algebra*, Princeton University Press, 1956, [book](https://doi.org/10.1515/9781400883844), “Homology,” particularly graded modules and double complexes, and “Derived Functors of Tensor Product and Hom”.
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [book](https://doi.org/10.1017/CBO9781139644136), “Derived Functors,” for tensor complexes and balancing.
