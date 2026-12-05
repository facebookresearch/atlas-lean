# A null homotopy class has a one-simplex-higher witness

For a Kan complex X, vertex v, n≥0 and an n-simplex α whose boundary is constant v, [α]=[v] in πₙ(X,v) if and only if there is an (n+1)-simplex z with d_(n+1)z=α and dᵢz=v for 0≤i≤n.

## Proof sketch

From a boundary-fixed homotopy α→v, prescribe that homotopy on the last face of ∂Δ[n+1]×Δ[1] and prescribe v on its other faces and final endpoint. Lift the boundary/endpoint pushout-product and restrict the lift to the initial endpoint. Conversely prescribe z on $Δ[n+1]×\{0\}$, v on the other endpoint and on Λ_(n+1)[n+1]×Δ[1]. Lift the horn/boundary pushout-product; its last-face restriction is the boundary-fixed homotopy α→v. This also covers n=0, where the original boundary is empty.

## Depends on

- [Based homotopy sets of a Kan complex](based-kan-homotopy-sets.md)

## Proof depends on

- [Anodyne extensions and monomorphisms have an anodyne pushout-product](anodyne-monomorphism-pushout-product.md)

## Sources

- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, American Mathematical Society, 1999, DOI 10.1090/surv/063 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-model-cats.pdf), Lemma3.4.5, pp85–86; the two full relative-prism diagrams read.
