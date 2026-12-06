# A fibre-homotopic map to an isomorphism of minimal fibrations is an isomorphism

Let p:X→Y and q:Z→Y be Kan fibrations, q minimal, and f,g:X→Z over Y joined by a fibrewise homotopy. If g is an isomorphism, f is an isomorphism.

## Proof sketch

Induct on simplex dimension. Lift target boundaries through the already bijective lower-dimensional f. Fill an endpoint prism and a relative terminal-sharing two-horn to obtain a boundary-fixed path from f(x) to the target simplex; minimality gives surjectivity. For injectivity, use the two homotopies from the common f-image in an initial-sharing relative horn. Its missing edge joins g(x) to g(y) with fixed boundary, so minimality and bijectivity of g give x=y.

## Depends on

- [Minimal Kan fibration](minimal-kan-fibration.md)

## Proof depends on

- [Kan fibrations transport along a base homotopy](fiber-transport-over-simplicial-homotopy.md)
- [Anodyne extensions and monomorphisms have an anodyne pushout-product](anodyne-monomorphism-pushout-product.md)

## Sources

- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, American Mathematical Society, 1999, DOI 10.1090/surv/063 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-model-cats.pdf), Lemma3.5.6, pp91–92, simplexwise bijectivity argument with relative prisms and two-horns.
