# Stable invertible homotopy and operator K1

For a unital complex C-star algebra \(C\), form
\(\mathrm{GL}_\infty(C)\) from all finite invertible matrices, with
stabilization \(u\mapsto\operatorname{diag}(u,1)\). Two representatives
are identified when, after padding into one finite matrix algebra, a
norm-continuous path of invertible matrices joins them.

The identity component \(\mathrm{GL}_\infty(C)_0\) uses this finite-stage
path relation. Define
\[
 K_1^{\mathrm{un}}(C)
   =\mathrm{GL}_\infty(C)/\mathrm{GL}_\infty(C)_0.
\]
The group operation is induced by multiplication. The block-sum operation
gives the same group law, and stabilization is needed for commutativity.

For a possibly nonunital \(A\), use its forced unitization and scalar
quotient to define
\[
 K_1(A)=\ker\bigl(K_1^{\mathrm{un}}(A^+)
             \xrightarrow{\epsilon_*}K_1^{\mathrm{un}}(\mathbb C)\bigr).
\]
Both the relative group and its defining map must be constructed, including
the case \(A=0\).

The unitary picture follows from the polar deformation of invertible
matrices. It is a comparison with the defining group, not a replacement by
one fixed matrix size. An element whose first nontrivial representative
occurs in a larger corner must remain visible.

Nonunital star homomorphisms act by their forced-unitization maps. A
point-norm homotopy of such maps must induce equal maps on \(K_1\), with
the finite-stage path endpoints preserved.

## Depends on

- [Nonunital C-star algebras](../../../cstar-algebra.md).
- [Unitization inclusion](../../../../not-yet-classified/unitization/unitization-inclusion.md).
- [Scalar character of unitization](../../../../not-yet-classified/unitization/unitization-character.md).
- [Matrix unitization map](../../../../not-yet-classified/unitization/matrix-unitization-map.md).

## Proof depends on

- [Tensor products and compact stabilization](cstar-tensor-products.md).
- [Homotopy of star homomorphisms](../../../../not-yet-classified/homotopy/homotopic.md).

## Expansion

Separate stable invertible matrices, the finite-stage path equivalence, its
normal subgroup and quotient, block-sum commutativity, and the relative
kernel. Then prove the unitary deformation and functoriality. The compact
stabilized-unitary picture needs its own comparison with these finite stages.

## Sources

- Bruce Blackadar, *K-Theory for Operator Algebras*.
