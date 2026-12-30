# A direct image basis on a base-changed affine chart

Let $A$ be a commutative ring and $B$ a commutative $A$-algebra with a finite
$A$-module basis $b_1,\ldots,b_d$. For any commutative $A$-algebra $C$, let

$$
h:\operatorname{Spec} B\times_{\operatorname{Spec} A}\operatorname{Spec} C
\longrightarrow \operatorname{Spec} C
$$

be the projection. Write $Z$ for its source. For every $s\in C$, the sections of
$h_*\mathcal O_Z$ over the principal open $D(s)$ identify with $C_s\otimes_A B$.
Under this identification the map

$$
C_s^d\longrightarrow (h_*\mathcal O_Z)(D(s)),\qquad
(c_i)_i\longmapsto\sum_{i=1}^d c_i\otimes b_i
$$

is an isomorphism of $C_s$-modules compatible with restrictions between principal
opens. Thus the sections $1\otimes b_i$ give a basis of the direct image as a
sheaf of modules. At $\mathfrak q\in\operatorname{Spec} C$ their images form a
basis of the coordinate ring of the fibre over $\kappa(\mathfrak q)$ as a vector
space over that field. This includes $d=0$, when $Z$ is empty.

## Depends on

- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md) for the finite basis, possibly empty.
- [Localization of a module at a multiplicatively closed subset](../../../../../Algebra/modules/module-localization.md), here at the powers of $s$.
- The direct image sheaf assigns to each open the sections on its inverse image. The fibre at a prime is the pullback along the spectrum of its residue field.

## Proof depends on

- The fibre product of two affine schemes over an affine scheme is the spectrum of the tensor product of their coordinate rings over the base ring.
- The principal opens form a basis for the topology of an affine scheme. On such an open the structure sheaf has the localized ring as its sections, with the canonical localization maps for restriction.
- Extending scalars carries a module basis to the pure tensors with first factor one (Mathlib, `Module.Basis.baseChange_apply`).
- Compatible module isomorphisms on a basis of opens give an isomorphism of sheaves of modules.

## Expansion

Check the tensor-factor conventions in the source. Describe the restriction maps
on the displayed basis and specialize the chart to the residue field, without
assuming the base change is flat.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/LinearAlgebra/TensorProduct/Basis.lean`, lines 64–77, for scalar extension of a basis. The direct image comparison is derived here.
