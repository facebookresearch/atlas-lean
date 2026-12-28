# Stable invertible homotopy and operator K1

For a unital complex C-star algebra $C$ let $\mathrm{GL}_\infty(C)$ be the group of the stable invertible matrices, and
$\mathrm{GL}_\infty(C)_0$ its subgroup of the elements that are joined to $1$ by a path at a finite stage, as defined in
[Stable invertible matrices and finite-stage paths](stable-path-relation-on-invertible-matrices.md). Define

$$
 K_1^{\mathrm{un}}(C)
   =\mathrm{GL}_\infty(C)/\mathrm{GL}_\infty(C)_0.
$$

This is a commutative group, and its operation is also induced by the block sum
([Stable path classes of invertible matrices form a commutative group](stable-components-of-invertible-matrices-form-a-commutative-group.md)). A unital star homomorphism $C\to D$, applied to the
entries of matrices, induces a homomorphism $K_1^{\mathrm{un}}(C)\to K_1^{\mathrm{un}}(D)$.

For a possibly nonunital $A$, use its forced unitization and scalar
quotient to define

$$
 K_1(A)=\ker\bigl(K_1^{\mathrm{un}}(A^+)
             \xrightarrow{\epsilon_*}K_1^{\mathrm{un}}(\mathbb C)\bigr).
$$

This defines the relative group and its map, including the case $A=0$.

## Depends on

- [Stable invertible matrices and finite-stage paths](stable-path-relation-on-invertible-matrices.md).
- [Nonunital C-star algebras](../../cstar-foundations/cstar-algebra.md).
- [Coefficient inclusion into a unitization](unitization-coefficient-inclusion.md).
- [Map induced on unitizations](unitization-star-map.md).
- [Scalar character of unitization](../../commutative-algebras-and-constructions/unitization/fst-star-alg-hom.md).
- [Matrix unitization map](../../commutative-algebras-and-constructions/unitization/matrix-unitization-map.md).

## Proof depends on

- [Stable path classes of invertible matrices form a commutative group](stable-components-of-invertible-matrices-form-a-commutative-group.md).

## Related topics

- [Invertible matrices over a C-star algebra deform to unitary matrices](unitary-picture-of-stable-invertible-matrices.md): the same group from unitary matrices.
- [Functoriality and homotopy invariance of operator K1](functoriality-and-homotopy-invariance-of-operator-k1.md): the maps induced by star homomorphisms of possibly nonunital algebras.

## Sources

- Bruce Blackadar, *K-Theory for Operator Algebras*.

The passages are Section 8.1 and Definition 8.1.1 of the second edition (1998), and 8.1.5 for the unitization, as recorded with
the scope details in the
[source inventory](../../../../../sources/functional-analysis-operator-k-foundations.md#relative-k1-scope).
