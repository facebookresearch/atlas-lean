# The D-terms of a derived couple as images of composites

In an abelian category let $i_q:D_q\to D_{q+1}$ be a sequence of
morphisms indexed by $q\in\mathbb Z$. For an exact couple this is the
sequence of transition maps in one fixed total degree. No boundedness
or exactness assumption is needed for the image calculation.

Start with $D_{0,q}=D_q$ and $i_{0,q}=i_q$. For $t\ge 0$ put
$D_{t+1,q}=\operatorname{im}(i_{t,q}:D_{t,q}\to D_{t,q+1})$.
Use the map $i_{t+1,q}:D_{t+1,q}\to D_{t+1,q+1}$ induced on images by
the commutative square from $i_{t,q}$ to $i_{t,q+1}$ with vertical
arrows $i_{t,q}$ and $i_{t,q+1}$. Regard $D_{t,q}$ as a subobject of
$D_{q+t}$ by composing the successive image inclusions, starting with
the identity for $t=0$.

For every integer $t\ge 0$ and every $q$, this subobject is

$$
D_{t,q}\cong\operatorname{im}(i_{q,t}^{\mathrm{comp}}:D_q\to D_{q+t}),
$$

where $i_{q,t}^{\mathrm{comp}}=i_{q+t-1}\circ\cdots\circ i_q$ for $t>0$
and $i_{q,0}^{\mathrm{comp}}$ is the identity.
Under these identifications $i_{t,q}$ is the restriction of $i_{q+t}$
to the indicated images. The identifications are natural for families
of maps $D_q\to\widetilde D_q$ commuting with the transition maps.

## Depends on

- [Abelian categories](../../additive-and-abelian-categories/abelian-categories/statement.md)
- [Subobjects of an object](../../morphism-and-object-properties/subobjects-and-subfunctors/subobjects-of-an-object/statement.md)
- [The coimage-to-image comparison](../../additive-and-abelian-categories/subobjects-images-and-serre-subcategories/the-coimage-to-image-comparison/statement.md), for the image as the kernel of the cokernel.

## Proof depends on

- [The coimage is isomorphic to the image in an abelian category](../../additive-and-abelian-categories/curriculum/README.md), so a morphism maps onto its image by an epimorphism.
- [Subobjects and quotient duality](../../additive-and-abelian-categories/subobjects-images-and-serre-subcategories/subobjects-and-quotient-duality/statement.md)

## Expansion

Separate the image factorization of the composite from compatibility
with maps of sequences. Keep the source index $q$ fixed as $t$ increases.

## Sources

- Mathlib, [The coimage is isomorphic to the image](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/Basic.lean#L394 "CategoryTheory.Abelian.coimageIsoImage"), for the image factorization.

The image calculation and its naturality are derived here from the
image construction in an abelian category.
