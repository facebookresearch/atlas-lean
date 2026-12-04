# Marked Cartesian equivalences are preserved by external products

For bases S,T and marked Z over T, external product X↦X×Z sends Cartesian equivalences over S to Cartesian equivalences over S×T.

## Proof sketch

Use the independent small-object factorization for the countable marked-anodyne generators over S. Their endpoints are aleph1-presentable: they are countable colimits of finite marked pieces, and aleph1-filtered colimits commute with countable limits of sets, also in the slice over S. Choose κ=aleph1. The small-object unit is marked anodyne and its target satisfies the marked-anodyne lifting criterion, hence is a naturally marked Cartesian fibration. Functoriality replaces a Cartesian equivalence by one between these targets. The sharp mapping tests there are Kan; using them with the two targets constructs a two-sided marked-cylinder homotopy inverse directly. Its external product with arbitrary Z retains that inverse, so all sharp tests see a weak equivalence. Finally each replacement unit times Z is marked anodyne by the marked pushout-product theorem with the monomorphism empty→Z. Sharp-test triviality and two out of three give the assertion. This uses neither a Cartesian-model trivial-cofibration replacement nor the finite-A unit as a marked-anodyne map.

## Depends on

- [Cartesian equivalence of marked simplicial sets](quasi-categories-and-functors/cartesian-equivalence-of-marked-simplicial-sets.md)
- [Marked simplicial set](quasi-categories-and-functors/marked-simplicial-set.md)

## Proof depends on

- [Functorial small object factorization with its filtered continuity](../../../homotopical-algebra/model-category-development/model-structure-recognition/functorial-small-object-argument.md)
- [Marked simplicial sets over a base form a locally finitely presentable category](marked-simplicial-sets-and-anodyne-maps/marked-set-category-locally-finitely-presentable.md)
- [Countable Kan marking maps suffice for marked anodyne generation](marked-simplicial-sets-and-anodyne-maps/marked-anodyne-countable-generators.md)
- [Marked anodyne lifting is the marked Cartesian-edge criterion](marked-simplicial-sets-and-anodyne-maps/marked-anodyne-lifting-criterion.md)
- [Marked anodyne maps are stable under pushout products](marked-simplicial-sets-and-anodyne-maps/marked-anodyne-pushout-product.md)
- [Sharp marked restriction maps into Cartesian fibrations are Kan fibrations](sharp-marked-mapping-kan-fibration.md)
- [Marked anodyne maps give trivial sharp Cartesian restriction maps](marked-simplicial-sets-and-anodyne-maps/marked-anodyne-sharp-test-trivial.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies170, Princeton University Press(2009), corrected author edition2August2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition3.1.4.2 and complete replacement/product proof.
