# Homotopy orbits and fixed points of coherent group spaces

For a coherent group-space X:BG→Spaces, define X_hG=colim_BG X and X^hG=lim_BG X. Their defining properties are Map(X_hG,Y)≃Map_Fun(BG,Spaces)(X,constY) and Map(Y,X^hG)≃Map_Fun(BG,Spaces)(constY,X), natural in Y. In the specified simplicial circle-action model, these are the derived orbit and fixed-point constructions; under the continuous/simplicial action comparison the orbit object is the derived Borel construction. These are space-valued objects, with no spectrum or strict-fixed-point substitution.

## Proof sketch

Use the infinity-categorical colimit/limit adjunctions to the constant diagram functor. In a projective strict G-space model, choose a free contractible cofibrant G-space EG→*. For fibrant RX, the derived fixed-point object is Map_G(EG,RX), and the derived orbit object is the Borel construction EG×_G X with the appropriate cofibrant action replacement. Underlying fibrant replacement alone does not turn strict fixed points into homotopy fixed points. Equivalently one may choose a specified injective action model and its actual derived fixed-point functor. TV identifies the coherent circle-action category with the simplicial group-action model; transport these derived constructions through that source equivalence.

## Depends on

- [Coherent infinity-group actions on spaces](coherent-group-action-on-space.md)
- [Limit in an infinity-category](../../../infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)
- [Colimit in an infinity-category](../../../infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)
- [Integer-quotient lifts model degree-one circle maps equivariantly](degree-one-mapping-lifts-and-source-model.md)

## Expansion

Provide the actual simplicial/continuous group-action comparison and Borel/fixed-point model identifications for the chosen project representation. The source's coherent limit/colimit definitions remain full; no finite-group, discrete-group or spectrum-only proxy.

## Sources

- TV15 §2.3 S1-T model and Corollary2.19, printed p43
- HSS17 Definition2.13 and Theorem2.14 proof, printed pp13–14

- Bertrand Toën and Gabriele Vezzosi, *Caractères de Chern, traces équivariantes et géométrie algébrique dérivée*, Selecta Mathematica 21 (2015), 449–554, DOI 10.1007/s00029-014-0158-6 — [fixed checked author edition](https://arxiv.org/pdf/0903.3292v2).
- Marc Hoyois, Sarah Scherotzke and Nicolò Sibilla, *Higher traces, noncommutative motives, and the categorified Chern character*, Advances in Mathematics (2017), DOI 10.1016/j.aim.2017.01.008 — [fixed checked edition](https://arxiv.org/pdf/1511.03589v3).
