# Small-limit preservation detects filteredness

Let $\kappa$ be an infinite regular cardinal and $I$ a $U$-small
infinity-category. If $\operatorname{colim}_I:\operatorname{Fun}(I,\mathrm{Spc}_U)
\to\mathrm{Spc}_U$ preserves $\kappa$-small limits, then $I$ is
$\kappa$-filtered. The converse is the theorem on [filtered colimits and small limits of spaces](../../../limits-and-colimits/infinity-categorical-limits/filtered-colimits-small-limits-spaces.md).

## Proof sketch

For a $\kappa$-small diagram $q:K\to I^{\mathrm{op}}$, take the limit
$P=\lim_K yq$ in $\operatorname{Fun}(I,\mathrm{Spc}_U)$, using
$y:I^{\mathrm{op}}\to\operatorname{Fun}(I,\mathrm{Spc}_U)$. By Yoneda,
$P(i)$ is the space of cones on $q$ with vertex $i$. If no cone exists
then $P$ is pointwise initial, and its colimit is empty. Each representable
$y(i)$ has contractible colimit, since its category of elements is the
undercategory $I_{i/}$ with initial object $\operatorname{id}_i$.
Preservation of the limit of $yq$ would therefore identify the empty
space with the limit of a diagram of terminal spaces, which is terminal.
Thus every such $q$ has a cone, or dually every $\kappa$-small diagram
in $I$ has a cocone.

## Depends on

- [Kappa-filtered infinity-category](../../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/kappa-filtered-infinity-category.md)
- [Space-valued presheaves on a small infinity-category](../../infinity-category-theory/yoneda-and-presheaves/infinity-presheaf-category.md)
- [Colimit in an infinity-category](../../infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)

## Proof depends on

- [Higher Yoneda evaluation for arbitrary presheaves](../../infinity-category-theory/yoneda-and-presheaves/infinity-yoneda-evaluation.md)
- [Limits and colimits in functor infinity-categories are pointwise](../../infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Expansion

1. Express the cone space of a $\kappa$-small diagram by Yoneda evaluation
   on its limit of representables, including the empty diagram.
2. Compute the colimit of each representable through its undercategory,
   and compare the colimit of the cone presheaf with the limit of those colimits.
3. Convert the resulting nonempty cone space to the $\kappa$-filtered
   cocone-extension criterion in the opposite category.

## Sources

- Jacob Lurie, *Higher Topos Theory*, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.3.3.3, proof of (2) implies (1), p. 391; Lemmas 5.1.5.2 and 5.3.3.2.
