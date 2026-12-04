# Connecting map of a based Kan fibration

For a Kan fibration p:X→Y between Kan complexes, a vertex v of X, and the fibre F over p(v), there is for every n≥1 a well-defined natural pointed map ∂:πₙ(Y,p(v))→π_(n−1)(F,v). If α is a based n-simplex, choose a lift γ over α whose faces dᵢγ are v for i<n; then ∂[α]=[dₙγ].

## Proof sketch

The prescribed faces form Λ_n[n], so Kan lifting supplies γ. The last face lies in F and its own boundary is v. If α,β represent the same class and γ,δ are chosen lifts, prescribe γ and δ at the endpoints of Δ[n]×Δ[1] and v on Λ_n[n]×Δ[1], over the boundary-fixed homotopy α→β. The horn/boundary pushout-product is anodyne, hence has a lift. Its last-face restriction is a homotopy in F from dₙγ to dₙδ. Constant representatives admit constant lifts, so the map is pointed. A morphism of based fibrations carries a chosen lift to a lift; the preceding independence proves naturality.

## Depends on

- [Based homotopy sets of a Kan complex](based-kan-homotopy-sets.md)

## Proof depends on

- [Anodyne extensions and monomorphisms have an anodyne pushout-product](anodyne-monomorphism-pushout-product.md)

## Sources

- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, American Mathematical Society, 1999, DOI 10.1090/surv/063 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-model-cats.pdf), Construction preceding Lemma3.4.8 and Lemma3.4.8, pp87–88; the original homotopy-of-lifts proof and its naturality consequence checked.
