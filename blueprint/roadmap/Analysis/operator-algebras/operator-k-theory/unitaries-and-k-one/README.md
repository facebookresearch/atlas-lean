# Unitary models of K1

The statements below develop unitary models of k1.

## Statements

- [Functoriality of operator K1](operator-k1-functoriality.md)
- [Homotopy invariance of operator K1](operator-k1-homotopy-invariance.md)
- [K1 and suspended K0](k1-suspension-comparison.md)
- [K1 of the circle algebra](operator-k1-circle.md)
- [K1 of the complex scalars](operator-k1-complex-scalars.md)
- [Operator K1 by stable unitary homotopy](operator-k1-unitary-homotopy.md)
- [Polar deformation identifies the K1 models](stable-invertible-unitary-comparison.md)
- [Relative stable unitary groups](relative-stable-unitaries.md)

## Further constructions and comparisons

- [Path connectedness of finite complex unitary groups](complex-unitary-path-connected.md)
- [Relative K1 and the scalar kernel](relative-k1-unitization-comparison.md)
- [The stable matrix block-sum law](stable-unitary-block-sum-law.md)
- [The unital comparison for operator K1](unital-k1-unitary-comparison.md)
- [The unital stable invertible homotopy picture](unital-stable-invertible-homotopy.md)
- [The unital stable unitary homotopy picture](unital-stable-unitary-homotopy.md)

### Stable invertible homotopy and operator K1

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

- Bruce Blackadar, *K-Theory for Operator Algebras*.

Edition, passage and scope details are recorded in the
[source inventory](../../../../../sources/functional-analysis-operator-k-foundations.md#relative-k1-scope).
