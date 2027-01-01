# Translation stabilizer and the kernel after field extension

Let $A$ be an abelian variety over a field $k$ and $L$ any line bundle on $A$. Write $\varphi_L:A\to A^\vee$ for the homomorphism defined by the family of translates of $L$ tensored with its inverse. The set of points $a\in A$ such that $t_a^*L_{k(a)}\simeq L_{k(a)}$ is the underlying closed set of $\ker\varphi_L$.

For every field extension $E/k$, the scheme $\ker\varphi_{L_E}$ identifies with $(\ker\varphi_L)_E$. In particular the translation stabilizer has the same dimension over $E$ as over $k$. No ampleness hypothesis is needed.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$
- [Line Bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md), for $L$
- [Theorem of the cube, theorem of the square and the seesaw principle](theorem-of-the-cube.md),
  for the stabilizer $K(L)$ in item 5
- [Dual abelian variety](dual-abelian-variety.md), for the homomorphism $\varphi_L$ and the dimension of its target
- For a scheme point $a$, $k(a)$ is its residue field. Translation by its canonical $k(a)$-point is denoted by $t_a$.

## Proof depends on

- Over each field extension the zero point of the dual classifies the trivial line bundle. A rigidification at the origin can be chosen over that field and does not change the underlying isomorphism class.
- [Dual abelian variety](dual-abelian-variety.md), for compatibility of the dual and the normalized universal family with field extension.
- Kernels are fibre products with the identity section.
- The dimension of a scheme of finite type over a field is unchanged by extending the field.

## Expansion

Check the stabilizer convention against the source. Evaluate the classifying morphism over the residue field of each point, then use the universal property after extension of scalars. Take dimension on the kernel scheme without assuming it is reduced.

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008), for the setting of the vanishing theorem.
