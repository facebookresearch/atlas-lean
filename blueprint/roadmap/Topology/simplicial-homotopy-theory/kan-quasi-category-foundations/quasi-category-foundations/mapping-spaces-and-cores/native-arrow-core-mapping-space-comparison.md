# The arrow-core fiber computes the derived mapping space

For a simplicial set $X$, let $K_{\mathrm{inv}}(X)$ consist of simplices whose every
edge admits an inverse edge and two 2-simplices exhibiting the two inverse composites
as degenerate identities. For a quasi-category $C$ and vertices $x,y$, the simplicial
pullback
\[
K_{\mathrm{inv}}(C^{\Delta^1})
\times_{K_{\mathrm{inv}}(C^{\Delta^0})\times K_{\mathrm{inv}}(C^{\Delta^0})}
K_{\mathrm{inv}}(\Delta^0)
\]
uses the two endpoint evaluations and the chosen point $(x,y)$.
It is naturally equivalent to the Kan fiber of $C^{\Delta^1}\to C\times C$ at
$(x,y)$, hence to $\operatorname{Map}_C(x,y)$.

## Proof sketch

Identify $C^{\Delta^0}$ with $C$ and the core of $\Delta^0$ with the terminal
simplicial set. The inverse-witness comparison identifies $K_{\mathrm{inv}}$ with
the maximal core on quasi-categories. The latter right adjoint preserves this
pullback. Its fixed-endpoint fiber is already Kan and equals its own core.

## Depends on

- [Mapping Space](../../../../not-yet-classified/stable-infinity-mapping-spaces/mapping-space.md)
- [Quasi-categories and inner horn fillers](../../quasi-category.md)
- [Fixed-endpoint arrow fibres are Kan mapping spaces](arrow-mapping-fibre-is-kan.md)
- [The maximal core is right adjoint to groupoid inclusion](core-right-adjoint.md)

## Proof depends on

- [Equivalence edges are exactly edges with inverse simplices](equivalence-edge-inverse-witness-comparison.md)

## Sources

- Emily Riehl and Dominic Verity, Elements of Infinity-Category Theory, Cambridge University Press (2022) — [checked edition](https://emilyriehl.github.io/files/elements.pdf), Definition 3.2.1, Proposition 3.4.10 and Lemma 12.1.12.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Definition 1.2.2.1 and §1.2.2 mapping-space models.
- Atlas, `MathlibExt/AlgebraicTopology/QuasicategoricalModels.lean`, revision `d5d261f0972b94044ee6a1ecba3874691bdb7f46`: `IsEquivalenceEdge`, `IsCoreSimplex`, `coreSubcomplex` and `core`, the specified inverse-witness subcomplex construction.
