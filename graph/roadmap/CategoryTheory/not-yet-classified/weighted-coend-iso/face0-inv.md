# Face0 inv

On a `V`-enriched index `A` over a braided closed base, let `eW`, `eQ` be
component isomorphisms of the weights `W`, `W'` and diagrams `Q`, `Q'`. Assume
weight-action compatibility `hW`: for every `a`, `b`,
`MonoidalClosed.uncurry (W.map (op b) (op a)) ≫ (eW a).hom =
 ((eW b).hom ⊗ₘ 𝟙 (a ⟶[V] b)) ≫
 MonoidalClosed.uncurry (W'.map (op b) (op a))`.
Then `objectIso.inv` and `relationIso.inv` intertwine the two weight faces.
