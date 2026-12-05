# A Kan fibration with homotopically trivial fibres lifts every boundary

Let p:X→Y be a Kan fibration of simplicial sets. Assume every fibre over a vertex of Y is nonempty, has singleton π₀, and has singleton πₙ at every basepoint for n≥1. Then p has the right lifting property against all ∂Δ[n]→Δ[n]. The base Y need not itself be Kan.

## Proof sketch

Factor p=p′r by the minimal-fibration replacement, where r is boundary-injective and p′ is a minimal subfibration. The maps on each fibre make a fibre of p′ a retract of a fibre of p, so it is nonempty and its pointed homotopy sets are trivial. Minimality makes p′ locally trivial over every base simplex. A lifting square for ∂Δ[n]→Δ[n] therefore identifies with a boundary-filling problem in one such fibre, solved by the nonempty acyclic Kan boundary criterion. Hence p′ and then its composite with r are boundary-injective.

## Depends on

- [Based homotopy sets of a Kan complex](based-kan-homotopy-sets.md)

## Proof depends on

- [Every Kan fibration retracts onto a minimal subfibration](minimal-fibration-replacement.md)
- [Minimal Kan fibrations are simplicially locally trivial](minimal-fibrations-are-locally-trivial.md)
- [A nonempty homotopically trivial Kan complex lifts every boundary](acyclic-nonempty-kan-boundary-lifting.md)

## Sources

- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, American Mathematical Society, 1999, DOI 10.1090/surv/063 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-model-cats.pdf), Definition3.5.1, Corollary3.5.2 and Corollary3.5.10, pp89 and95; minimal replacement Theorem3.5.9 read in full, prior source packet preserves its original Zorn/prism proof.
