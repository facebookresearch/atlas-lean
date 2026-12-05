# The coproduct bar computes a pushout

For an infinity-category C with finite coproducts and a span X←Y→Z, the pushout X⊔_Y Z exists exactly when |Bar_Y(X,Z)| exists. When either exists, the natural comparison |Bar_Y(X,Z)|→X⊔_Y Z is an equivalence.

## Proof sketch

For each target T, mapping out of the bar gives the cosimplicial replacement of Map(X,T)→Map(Y,T)←Map(Z,T). Its limit is the homotopy pullback. The mapping-space characterization of colimits therefore gives exactly the pushout universal property, including the existence assertion. Equivalently, apply the source simplex-resolution criterion to $[n]↦Δ^{0,1}⊔(Δ^0)^⊔n⊔Δ^{0,2}$ over the span.

## Depends on

- [Two-sided bar for a span and coproducts](two-sided-coproduct-bar.md)
- [Geometric realization of a simplicial object](../../functors-and-equivalences/functors-and-adjunctions/simplicial-geometric-realization.md)
- [Colimit in an infinity-category](../infinity-colimit.md)

## Sources

- Tom Bachmann and Marc Hoyois, Norms in motivic homotopy theory, Astérisque 425 (2021), DOI 10.24033/ast.1147; locators in the [author copy dated 28 May 2020](https://hoyois.app.uni-regensburg.de/papers/norms.pdf), Lemma 2.7, p. 12, including the displayed span-resolution proof.
