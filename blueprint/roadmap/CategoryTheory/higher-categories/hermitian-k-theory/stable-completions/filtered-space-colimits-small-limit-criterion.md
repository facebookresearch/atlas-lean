# Filtered space colimits and small limits

Let $\kappa$ be an infinite regular cardinal in $U$ and let $I$ be a $U$-small $\infty$-category. If $\operatorname{colim}_I\colon\operatorname{Fun}(I,\mathrm{Spc}_U)\to\mathrm{Spc}_U$ preserves $\kappa$-small limits, then $I$ is $\kappa$-filtered. The converse is the theorem on [filtered colimits and small limits of spaces](../../../limits-and-colimits/infinity-categorical-limits/filtered-colimits-small-limits-spaces.md).

## Proof sketch

For a $\kappa$-small diagram $q\colon K\to I^{\mathrm{op}}$, form $P=\lim_K yq$ in $\operatorname{Fun}(I,\mathrm{Spc}_U)$ with covariant representables $y\colon I^{\mathrm{op}}\to\operatorname{Fun}(I,\mathrm{Spc}_U)$. The value $P(i)$ is the space of cones on $q$ with vertex $i$. If none exists then $P$ is pointwise initial. The colimit of each representable is contractible: its category of elements $I_{i/}$ has initial object $\mathrm{id}_i$. Preservation of the limit would identify the empty space with the limit of the resulting diagram of terminal spaces. Thus each such $q$ has a cone, or dually each $\kappa$-small diagram in $I$ has a cocone.

## Depends on

- [Kappa-filtered infinity-category](../../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/kappa-filtered-infinity-category.md)
- [Space-valued presheaves on a small infinity-category](../../infinity-category-theory/yoneda-and-presheaves/infinity-presheaf-category.md)
- [Colimits in functor infinity-categories are pointwise](../../infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Proof depends on

- [Higher Yoneda evaluation for arbitrary presheaves](../../infinity-category-theory/yoneda-and-presheaves/infinity-yoneda-evaluation.md)
- [Filtered colimits and small limits of spaces](../../../limits-and-colimits/infinity-categorical-limits/filtered-colimits-small-limits-spaces.md)

## Expansion

1. Identify the limit of representables with the cone-space presheaf of a small diagram, including the empty diagram.
2. Compute the colimits of the representables by their undercategories.
3. Deduce existence of an opposite cocone.

## Sources

- Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012. — [publication](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf). Checked edition: Full corrected author text headed 2 August 2012; numbered locators and printed pages refer to that edition. Proposition 5.3.3.3 with full proof, pp. 390–391.
