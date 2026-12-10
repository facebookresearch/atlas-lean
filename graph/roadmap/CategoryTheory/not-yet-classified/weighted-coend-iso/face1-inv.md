# Face1 inv

On a `V`-enriched index `A` over a braided closed base, let `eW`, `eQ` be
component isomorphisms of the weights `W`, `W'` and diagrams `Q`, `Q'`. Assume
diagram-action compatibility `hQ`: for every `a`, `b`,
`MonoidalClosed.uncurry (Q.map a b) ≫ (eQ b).hom =
 ((eQ a).hom ⊗ₘ 𝟙 (a ⟶[V] b)) ≫ MonoidalClosed.uncurry (Q'.map a b)`.
Then `objectIso.inv` and `relationIso.inv` intertwine the two diagram faces.
