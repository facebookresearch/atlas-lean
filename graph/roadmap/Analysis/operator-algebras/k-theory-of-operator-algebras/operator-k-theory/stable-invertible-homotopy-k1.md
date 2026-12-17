# Stable invertible homotopy and operator K1

For a unital complex C-star algebra $C$, form
$\mathrm{GL}_\infty(C)$ from all finite invertible matrices, with
stabilization $u\mapsto\operatorname{diag}(u,1)$. Two representatives
are identified when, after padding into one finite matrix algebra, a
norm-continuous path of invertible matrices joins them.

The identity component $\mathrm{GL}_\infty(C)_0$ uses this finite-stage
path relation. Define

$$
 K_1^{\mathrm{un}}(C)
   =\mathrm{GL}_\infty(C)/\mathrm{GL}_\infty(C)_0.
$$

The group operation is induced by multiplication. The block-sum operation
gives the same group law, and stabilization is needed for commutativity.

For a possibly nonunital $A$, use its forced unitization and scalar
quotient to define

$$
 K_1(A)=\ker\bigl(K_1^{\mathrm{un}}(A^+)
             \xrightarrow{\epsilon_*}K_1^{\mathrm{un}}(\mathbb C)\bigr).
$$

This defines the relative group and its map, including the case $A=0$.

Polar deformation of invertible matrices identifies this stable group with
the unitary picture. Representatives in every finite corner are retained.

Nonunital star homomorphisms act by their forced-unitization maps.
Point-norm homotopic maps induce equal maps on $K_1$, with the stated
finite-stage endpoints.

## Depends on

- [Nonunital C-star algebras](../../cstar-foundations/cstar-algebra.md).
- [Coefficient inclusion into a unitization](unitization-coefficient-inclusion.md).
- [Map induced on unitizations](unitization-star-map.md).
- [Scalar character of unitization](../../c-star-algebra-constructions/unitization-of-c-algebras/the-scalar-projection-from-a-c-star-unitization/fst-star-alg-hom.md).
- [Matrix unitization map](../../c-star-algebra-constructions/matrix-c-algebras/unitization/matrix-unitization-map.md).

## Proof depends on

- [Tensor products and compact stabilization](cstar-tensor-products.md).
- [Homotopy of star homomorphisms](../homotopies-of-homomorphisms-and-paths-of-unitari/homotopy/homotopic.md).

## Expansion

Separate stable invertible matrices, the finite-stage path equivalence, its
normal subgroup and quotient, block-sum commutativity, and the relative
kernel. Then prove the unitary deformation and functoriality. The compact
stabilized-unitary picture needs its own comparison with these finite stages.

## Sources

- Bruce Blackadar, *K-Theory for Operator Algebras*.

Edition, passage and scope details are recorded in the
[source inventory](../../../../../sources/functional-analysis-operator-k-foundations.md#relative-k1-scope).
