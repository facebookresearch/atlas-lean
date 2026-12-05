# Accessibility of sections

For a Cartesian or cocartesian fibration over a U-small simplicial set, with accessible fibers and accessible transport functors, the section infinity-category is accessible. A functor from accessible C into it is accessible exactly when its vertex evaluations are accessible.

## Proof sketch

Apply the skeletal section-gluing theorem to the subcategory of accessible categories and accessible functors. It has small limits created in the ambient category, is closed under small-domain arrow functors, and the endpoint criterion follows from pointwise filtered colimits. This gives both the accessibility and the vertexwise criterion.

## Depends on

- [Accessible infinity-category](../../accessible-infinity-category.md)
- [Accessible functor of infinity-categories](../../accessible-infinity-functor.md)

## Proof depends on

- [Skeletal gluing for sections](../../../../../higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/section-category-skeletal-gluing.md)
- [Limits of accessible categories](accessible-limit-closure.md)
- [Accessibility of a small-domain functor category](accessible-functor-category.md)
- [Colimits in functor infinity-categories are pointwise](../../../../../higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Corollary 5.4.7.17, both Cartesian/cocartesian cases and vertexwise criterion.
