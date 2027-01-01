# Inclusion- and unification-based pointer analysis

Flow-insensitive points-to analysis with the allocation-site abstraction. Andersen's analysis generates inclusion constraints, solved as in [Andersen's analysis in cubic time](andersen-s-analysis-in-cubic-time.md); Steensgaard's analysis treats assignments as bidirectional and solves equality constraints by unification in almost linear time, at a loss of precision. Neither is the most precise flow-insensitive analysis. See [Soundness of Andersen's analysis for labelled allocation sites](../andersen-points-to-soundness/andersen-soundness-for-labelled-heaps.md).

- [Andersen's inclusion constraints](andersen-s-inclusion-constraints.md)
- [Andersen's analysis in cubic time](andersen-s-analysis-in-cubic-time.md)
- [Precise flow-insensitive points-to sets for normalized assignments](precise-points-to-sets.md)
- [Andersen's analysis can report an unrealizable pointer](andersen-precision-gap.md)
- [Chakaravarthy's four-variable points-to example](chakaravarthy-points-to-example.md)
- [Steensgaard's unification constraints](steensgaard-s-unification-constraints.md)
- [Steensgaard's analysis in almost linear time](steensgaard-s-analysis-in-almost-linear-time.md)
- [Andersen's analysis is at least as precise as Steensgaard's](andersen-s-analysis-is-at-least-as-precise-as-ste.md)
