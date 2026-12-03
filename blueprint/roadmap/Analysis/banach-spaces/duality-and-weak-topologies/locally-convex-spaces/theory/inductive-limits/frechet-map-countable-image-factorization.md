# A Fréchet map covered by countably many Fréchet images factors through one

Let F,F_i be Fréchet spaces, E Hausdorff locally convex, and u:F→E, u_i:F_i→E continuous linear. If u(F)⊆union_i u_i(F_i), then u(F)⊆u_i(F_i) for some i. If that u_i is injective, u=u_i∘v for a continuous linear v:F→F_i.

## Proof sketch

The closed subspaces H_i={(x,y):u(x)=u_i(y)} of F×F_i are Fréchet, and their first projection images cover F. One image is nonmeagre, so the Fréchet proper-range/open-mapping theorem makes that projection onto. Injectivity identifies H_i with the graph of the unique factor v, whose continuity follows by the same open mapping theorem.

## Depends on

- [Fréchet spaces](../foundations/frechet-space.md)
- [Locally convex spaces over the real or complex field](../foundations/locally-convex-space.md)
- [Linear map](../../../../../../Algebra/modules/linear-map.md)

## Proof depends on

- [Open mapping theorem for Fréchet spaces](../../../f-spaces/open-mapping-frechet.md)
- [Baire category theorem for completely pseudometrizable spaces](../../../../../../Topology/general-topology/baire-category-theorem.md)

## Sources

- Alexandre Grothendieck, Produits tensoriels topologiques et espaces nucléaires, Memoirs of the American Mathematical Society 16 (1955), fourth printing 1966 — [source edition](https://webusers.imj-prg.fr/~leila.schneps/grothendieckcircle/PTT.pdf), Introduction IV, TheoremA, p.16, full closed-pullback proof.
