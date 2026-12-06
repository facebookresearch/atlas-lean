# The DG category of perfect modules

For a small k-linear DG category A over a field k, use the DG-module localization D(A), with canonical objectwise evaluation. Let Perf(A) be the thick idempotent-complete closure of the representable right modules in D(A). Choose a small full DG subcategory Perf_dg(A) of cofibrant right A-modules whose derived classes lie in Perf(A), containing a representative of every class of Perf(A). Its enrichment is inherited from the DG category of cofibrant modules.

The comparison results required by this model are H0(Perf_dg(A))≃Perf(A), identification of Perf(A) with the compact objects of D(A), and Morita equivalence of the small enhancements obtained from different choices. Their proofs are recorded as separate obligations below. This is the small model used in the Hochschild and Euler constructions.

## Construction

The chosen objects are all perfect; a subcategory that merely contains the perfect representatives may also contain nonperfect objects and does not give this model. The derived carrier is the localization of DG modules at componentwise quasi-isomorphisms. It is not formed by taking complexes of the abelian category of DG modules a second time.

## Depends on

- [DG category](../../not-yet-classified/dgcategory/dgcategory.md)
- [Right DG modules](../../not-yet-classified/dgquasi-functor-models/right-module.md)
- [DG-module derived localization](../../not-yet-classified/dgquasi-functor-models/module-derived.md)
- [Canonical module evaluation](../../not-yet-classified/dgquasi-functor-models/canonical-evaluation.md)
- [DG category of cofibrant modules](../../not-yet-classified/dgquasi-functor-models/dgderived-modules.md)

## Proof depends on

## Expansion

The small-model construction and its comparison with the perfect derived category remain separate support obligations. The cofibrant Hom comparison, the H0 equivalence, and the characterization of perfect objects as compact objects must be supplied at the chosen module model before this construction is ready. These results are not assumed as fields of the chosen DG subcategory.

## Sources

- Bernhard Keller, *On differential graded categories*, Proceedings of ICM Madrid 2006, volume II, 151–190 — [published survey author copy](https://arxiv.org/abs/math/0601185), §3.2 Proposition 3.1; §3.5, the definitions of tria(A)/per(A) and Corollary 3.7; §4.6, the small perdg(A) enhancement.
- Atlas-Lean, `MathlibExt/CategoryTheory/DGQuasiFunctorModels.lean`, the right DG module, canonical evaluation, DG-module localization and cofibrant-module constructors. These fix the derived carrier; their constructors do not assert the missing comparison results.
