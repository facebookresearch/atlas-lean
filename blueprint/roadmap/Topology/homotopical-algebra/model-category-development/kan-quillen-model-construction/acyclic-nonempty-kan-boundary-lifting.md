# A nonempty homotopically trivial Kan complex lifts every boundary

Let X be a nonempty Kan complex with π₀X a singleton and πₙ(X,v) a singleton for every vertex v and every n≥1. Then X→Δ[0] has the right lifting property against ∂Δ[n]→Δ[n] for every n≥0.

## Proof sketch

The n=0 lift is a vertex. For n>0, first note that a boundary map homotopic to an extendable boundary map extends: combine the homotopy with an extension at the final endpoint and fill the boundary/endpoint prism. Contract Λ_n[n] to its terminal vertex by the order map (j,0)↦j,(j,1)↦n. Lift the corresponding horn/endpoint prism to deform a given boundary map to g whose faces dᵢ are constant for i<n. The remaining face d_ng represents a class in π_(n−1)(X,v), including π₀ when n=1. It is null by hypothesis. The preceding one-simplex-higher witness fills g, and the initial prism observation gives a filler of the original boundary.

## Depends on

- [Connected components of a simplicial set](simplicial-connected-components.md)
- [Based homotopy sets of a Kan complex](based-kan-homotopy-sets.md)

## Proof depends on

- [A null homotopy class has a one-simplex-higher witness](kan-null-class-simplex-witness.md)
- [Anodyne extensions and monomorphisms have an anodyne pushout-product](anodyne-monomorphism-pushout-product.md)

## Sources

- Mark Hovey, *Model Categories*, Mathematical Surveys and Monographs 63, American Mathematical Society, 1999, DOI 10.1090/surv/063 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-model-cats.pdf), Lemma 3.4.6 and Proposition 3.4.7, pp. 86–87, for boundary normalization and extension.
