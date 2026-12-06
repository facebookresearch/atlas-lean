# Filtered sections and cofinal evaluation

Let κ<τ be infinite regular cardinals with μ^ν<τ for μ<τ,ν<κ. Suppose q:Y→K is a cocartesian fibration, K is τ-small, each fiber is τ-filtered and admits τ-small κ-filtered colimits, and every transport functor preserves those colimits. Then the section category is τ-filtered and each vertex evaluation is cofinal.

## Proof sketch

For any τ-small partial section diagram, form its relative cone over K. In κ stages adjoin cones for all κ-small diagrams after transporting them into each fiber. The power bound keeps the diagram τ-small. At the union the element category over each vertex is κ-filtered, so its colimit exists in the fiber; transport preserves these colimits and the pointwise relative Kan construction extends the partial diagram. Applied to a τ-small diagram of sections this gives a cone. Applied while prescribing a cone in one fiber it makes every evaluation overcategory τ-filtered and hence weakly contractible, proving cofinality.

## Depends on

- [Kappa-filtered infinity-category](kappa-filtered-infinity-category.md)
- [Cocartesian fibrations classify covariant category-valued diagrams](../../../higher-categories/infinity-category-theory/functors-and-equivalences/fibrations-and-straightening/cocartesian-fibration-classification.md)

## Proof depends on

- [Relative left Kan extensions are computed by transported fibre colimits](../../../adjunctions-and-kan-extensions/infinity-kan-extensions/pointwise-relative-left-kan-extension.md)
- [Higher Quillen Theorem A](../../../adjunctions-and-kan-extensions/infinity-kan-extensions/higher-quillen-theorem-a.md)
- [Small pieces of a filtered poset](filtered-poset-small-subset-decomposition.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Lemma 5.4.4.2, all hypotheses (i)–(iv), complete transfinite relative-cone proof, pp428–430.
