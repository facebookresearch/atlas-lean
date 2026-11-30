# Coherent change of indexing and base

For suitable indexing functors and compatible coefficient models, construct restriction/Kan-extension or base-change adjunctions and their localized and stabilized versions. Prove preservation of the appropriate local weak maps and Quillen criteria. Retain derived identity/composition, units, counits and Beck-Chevalley comparisons under their exactness hypotheses. An arbitrary square has a mate, but its mate is not automatically invertible. Coefficient change includes the actual comparison of the source stabilizing object with the target one.

## Depends on

- [Quillen presentation comparisons and coherence](presentation-comparisons.md)
- [Structured algebra under monoidal Quillen comparison](structured-quillen-transport.md)
- [Diagram model structures and realization](diagram-models-realization.md)
- [Enriched and monoidal left Bousfield localization](left-bousfield-localization.md)
- [Localization and stabilization comparison](localization-stabilization.md)

## Expansion

Retain the following mathematical requirements and their distinct source hypotheses.

- **16.1** For suitable functors between indexing categories or compatible indexed model categories, provide restriction/Kan-extension or analogous base-change adjunctions, including their localized and stabilized versions.

- **16.2** give criteria for these to be Quillen adjunctions, prove that the needed functors preserve local equivalences, and expose derived composition, identity, unit/counit, and Beck–Chevalley comparisons under stated hypotheses.

- **16.3** Specify when pullback is symmetric monoidal and when it transports operadic algebra and modules.

- **16.4** For change of coefficient model, include the specified comparison between the derived image of the source stabilizing object and the target stabilizing object.

## Source-specific criteria

### Coefficient change with coordinate comparisons

Let F left adjoint to H be an actual Quillen pair between pointed left proper cellular bases, with source and target coordinate functors G and G'. Give a specified natural comparison F G to G' F that is a weak equivalence on cofibrant objects, retaining both coordinate adjunctions and all comparison maps. Construct spectrum prolongation/restriction with original level/free values and stable Quillen behavior. For a base Quillen equivalence retain Hovey5.5's generating-domain or all-object comparison alternative and prove the spectrum Quillen equivalence. In a monoidal coordinate case give the actual derived comparison F(T_source) to T_target.

### Original Kan and localized/stable adjunctions

For suitable small ordinary/enriched indices J,K and an actual index functor j, construct original restriction and the weighted left/right Kan adjoints with full source/target naturality, both Hom maps, units/counits and triangles. On the original projective/injective models verify the source evaluation/colimit hypotheses for Quillen behavior. For localized and T-stable versions, prove preservation of the specified source local maps or full local-fibrant objects, retaining the actual T-coordinate/base comparison. Derive composition/identity and unit/counit compatibility from these same adjunctions, without replacing them by independently chosen pairs.

### Homotopy-exact Beck–Chevalley criteria

For a specified commuting square of small indexing/base functors with their actual adjunctions, construct the ordinary mate transformation from the given square and its original units/counits. Assume an explicit source homotopy-exact/cofinal comma-category criterion, or objectwise derived-Kan comparison on the relevant cofibrant diagrams proved from that criterion. Prove the derived Beck–Chevalley mate is an isomorphism, natural in diagrams and compatible with horizontal/vertical pasting and identity squares. State separately the actual symmetric monoidal pullback and tensor comparison hypotheses needed to transport operadic algebras/modules. A conclusion-equivalent assertion that the desired mate is already invertible is not an input.

### Related source criteria

- See [presentation comparisons](presentation-comparisons.md#source-specific-criteria).
- See [structured quillen transport](structured-quillen-transport.md#source-specific-criteria).

## References

- Mark Hovey, [*Spectra and symmetric spectra in general model categories*](https://arxiv.org/abs/math/0004051v3).
- Mark Hovey, *Model Categories*, AMS, 1999.
