# Pointed homotopy exact sequence of a Kan fibration

For p:X→Y a Kan fibration between Kan complexes, vertex v of X, and i:F→X the fibre inclusion over p(v), the sequence …→πₙ(F,v)→πₙ(X,v)→πₙ(Y,p(v))→π_(n−1)(F,v)→…→π₀(F,v)→π₀(X,v)→π₀(Y,p(v)) is exact as pointed sets: at each position with an incoming map, its image equals the preimage of the distinguished point. No surjectivity onto π₀Y is asserted.

## Proof sketch

At πₙX, a class represented in F maps to the constant class in Y. Conversely, if pα is null, lift its boundary-fixed homotopy to the constant map, with α prescribed at the initial endpoint and v on the boundary prism; the final simplex lies in F and represents [α]. This endpoint-lifting argument also proves exactness at π₀X. At πₙY, a based lift in X gives zero connecting class. Conversely, when ∂[α]=0, start with a horn lift γ; homotope its last face dₙγ to v inside F, prescribe this homotopy on that face and v on the other boundary faces, and lift the boundary/endpoint prism over the constant-in-time base α. The final simplex is a based lift of α. At πₙF, the last face of a horn lift defining ∂ becomes null in X by the one-simplex-higher witness. Conversely, if a based simplex α of F is null in X, the same witness supplies an (n+1)-simplex z of X with last face α and all other faces v. Its image pz is a based (n+1)-simplex of Y, and choosing z as its horn lift gives ∂[pz]=[α]. This argument includes n=0. Together these checks prove every image/kernel equality, including the cases the source leaves to the reader.

## Depends on

- [Based homotopy sets of a Kan complex](based-kan-homotopy-sets.md)
- [Connecting map of a based Kan fibration](kan-fibration-connecting-homotopy-map.md)

## Proof depends on

- [A null homotopy class has a one-simplex-higher witness](kan-null-class-simplex-witness.md)
- [Anodyne extensions and monomorphisms have an anodyne pushout-product](anodyne-monomorphism-pushout-product.md)

## Sources

- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, American Mathematical Society, 1999, DOI 10.1090/surv/063 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-model-cats.pdf), Lemma3.4.9, p88. Full omitted exactness cases derived explicitly from Lemmas3.4.5 and3.4.8 and Theorem3.3.2; no group law or full model structure assumed.
