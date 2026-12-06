# Pointwise colimits of sections

For a Cartesian fibration q:E→K, a diagram of sections has a colimit if every evaluated
diagram has a colimit in its fiber; the colimit section is evaluated pointwise. Dually,
cocartesian fibrations have pointwise limits whenever the fiber limits exist.

## Proof sketch

Use the Cartesian transport description of a section: its edge data are maps
x_k→F(e)x_l. The vertex colimits c_k=colim_i x_i(k) acquire these maps by composing
x_i(k)→F(e)x_i(l)→F(e)c_l and the colimit universal property; its uniqueness also
assembles all higher coherence. Maps from this cone section into a test section are
compatible families of vertex maps, whose compatibility spaces are limits. Mapping out
of each c_k replaces those spaces by the limits over i, and interchange of limits gives
the section-colimit universal property. No preservation of colimits by Cartesian
transport is required. Uniqueness gives the converse; taking opposites of the entire
construction gives pointwise limits for a cocartesian fibration.

## Depends on

- [Cartesian fibration of quasi-categories](../../higher-categories/infinity-category-theory/functors-and-equivalences/fibrations-and-straightening/cartesian-fibration.md)

## Proof depends on

- [Cartesian fibrations classify contravariant category-valued diagrams](../../higher-categories/infinity-category-theory/functors-and-equivalences/fibrations-and-straightening/cartesian-fibration-classification.md)
- [Cocartesian fibrations classify covariant category-valued diagrams](../../higher-categories/infinity-category-theory/functors-and-equivalences/fibrations-and-straightening/cocartesian-fibration-classification.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.1.2.2 and complete relative-cone proof, pp314–315; its opposite for limits.
