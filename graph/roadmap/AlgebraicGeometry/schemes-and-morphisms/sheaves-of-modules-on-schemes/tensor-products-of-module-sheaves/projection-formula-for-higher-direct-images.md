# Projection formula for higher direct images and a finite locally free sheaf

Let $f : X' \to X$ be a morphism of ringed spaces, for example of schemes, $\mathcal F$ a sheaf of $\mathcal O_{X'}$-modules and $\mathcal E$ a locally free sheaf of $\mathcal O_X$-modules of finite rank. Then for all $q \ge 0$ there is a natural isomorphism

$$
R^q f_* \mathcal F \otimes \mathcal E \ \cong \ R^q f_* (\mathcal F \otimes f^* \mathcal E) .
$$

The finite rank is needed. For $f : \coprod_{j \in \mathbb N} \operatorname{Spec} k \to \operatorname{Spec} k$ over a field $k$, $q = 0$, $\mathcal F = \mathcal O$ and $\mathcal E$ of infinite rank, the natural map is not surjective.

## Depends on

- [The direct image functor on sheaves](../../../../Topology/sheaves-on-spaces/direct-and-inverse-images-of-sheaves/the-direct-image-functor-on-sheaves.md)
- [Tensor product and inverse image of sheaves of modules on ringed spaces](tensor-product-and-inverse-image-on-ringed-spaces.md)
- [Higher direct images of sheaves of modules on ringed spaces](higher-direct-images-of-sheaves-of-modules.md)

## Proof depends on

- [Projection formula for the direct image and a finite locally free sheaf](projection-formula-for-the-direct-image.md), which is the case $q = 0$
- [Tensoring with a finite locally free sheaf is exact and preserves injective sheaves of modules](tensoring-with-a-finite-locally-free-sheaf.md)
- [An exact functor may be pulled out of a right derived functor](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/right-derived-functors/right-derived-comparison/right-derived-comp-iso.md), for $- \otimes \mathcal E$ after $f_*$
- [Precomposing with an exact functor which preserves injective objects](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/right-derived-functors/right-derived-comparison/right-derived-comp-iso-of-preserves-inje.md), for $- \otimes f^* \mathcal E$ before $f_*$

## Expansion

The proof composes the four pages under Proof depends on: it computes the derived functors of $f_*(-) \otimes \mathcal E \cong f_*(- \otimes f^* \mathcal E)$ in two ways. What is left is the comparison with the tag cited below.

## Related topics

- [Projection Formula Map](normalized-module-tensor-maps/projection-formula-map.md): the natural map for sheaves of modules on schemes

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, Tag 01E8 (not read; unverified).

The proof is derived here.
