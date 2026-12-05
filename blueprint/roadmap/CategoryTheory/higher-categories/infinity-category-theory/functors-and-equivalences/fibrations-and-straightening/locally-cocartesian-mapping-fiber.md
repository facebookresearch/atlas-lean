# Mapping-space fibres detect locally cocartesian edges

Let p:C→E be an inner fibration of quasi-categories, let α:e→e′, and let u:x→x′ lie over α. Then u is locally p-cocartesian exactly when, for every $z∈C_{e′}$, composition with u gives an equivalence $Map_{C_{e′}}(x′,z)≃hofib_α(Map_C(x,z)→Map_E(e,e′))$. The maps and homotopy fibres use coherent right-mapping/slice models. In particular this formula holds for every chosen local cocartesian lift.

## Proof sketch

Pull back to α:Δ[1]→E and take opposites in the source Cartesian-edge mapping-space criterion. The mapping-space map is a Kan fibration, and its fibre over α is unchanged by the edge pullback. The source proof compares that fibre and the fibre-category Hom through two trivial fibrations from the edge slice. Thus the criterion is a coherent homotopy-pullback assertion, not just a square in the homotopy category of spaces.

## Depends on

- [Locally cocartesian fibration](locally-cocartesian-fibration.md)
- [Right mapping-space model](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/mapping-spaces-and-cores/right-mapping-space.md)

## Proof depends on

- [Inner fibrations induce Kan fibrations on right mapping spaces](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/mapping-spaces-and-cores/right-mapping-space-inner-fibration.md)
- [Cartesian edges are detected by coherent mapping-space pullbacks](cartesian-edge-mapping-space-criterion.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Propositions 2.4.4.2 and 2.4.4.3, pp130–132, by opposites and edge pullback; retain the explicit Kan-slice precision in the final paragraph of the proof of 2.4.4.3.
