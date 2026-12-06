# Every Kan fibration retracts onto a minimal subfibration

Every Kan fibration p:X→Y factors as X --r→ X′ --p′→Y, where X′ is a subsimplicial set, p′ is minimal and r has the right lifting property against all simplex boundaries. There is a fibrewise deformation id_X→jr fixed on X′ and rj=id. No functorial minimal choice is asserted.

## Proof sketch

Choose one representative per related-simplex class, including all degenerate representatives, and a maximal subsimplicial representative subset by Zorn. A second maximal-domain deformation is extended across a missing simplex: first lift its prescribed boundary prism, then move the end simplex to its representative by a boundary-fixed path and relative two-horn. This gives the full deformation and the minimal retract. For a boundary lifting square against r, fill the final-endpoint prism; combine its r-image with the loop rH on the lifted simplex in a relative initial-sharing two-horn. The missing path fixes the boundary, so minimality gives the exact lift.

## Depends on

- [Minimal Kan fibration](minimal-kan-fibration.md)

## Proof depends on

- [Related degenerate simplices are equal](degenerate-related-simplices-equal.md)
- [A fibre-homotopic map to an isomorphism of minimal fibrations is an isomorphism](minimal-fibration-rigidity.md)
- [Anodyne extensions and monomorphisms have an anodyne pushout-product](anodyne-monomorphism-pushout-product.md)

## Sources

- Mark Hovey, *Model Categories*, Mathematical Surveys and Monographs 63, American Mathematical Society, 1999, DOI 10.1090/surv/063 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-model-cats.pdf), Theorem 3.5.9, pp. 93–95, for the two maximality arguments, the fibrewise deformation retract, and the boundary lifting property of the retraction.
