# Free DG modules and evaluation

For a small DG category T over a commutative ring R, an object x∈T and a cochain complex V of R-modules, the free right DG module F_x(V) has value T(y,x)⊗_R V at y. Its action is composition in T on the first factor. There is an enriched adjunction Hom_DGMod(F_x(V),M)≃Hom_Ch(R)(V,M(x)), natural in V and M, retaining the usual cochain tensor signs.

## Construction

Use the representable right module T(−,x), tensor it pointwise with V, and act by composition before the V-factor. Evaluation at the identity of x defines the adjunction; its inverse acts on that value using the DG module action. The enriched Yoneda identities give both inverse equations in every Hom degree.

## Depends on

- [Right Module](../../../not-yet-classified/dgquasi-functor-models/right-module.md)
- [Canonical Evaluation](../../../not-yet-classified/dgquasi-functor-models/canonical-evaluation.md)

## Sources

- Bernhard Keller, On differential graded categories, Proceedings of ICM Madrid 2006, Volume II, 151–190; locators in the [author copy dated 26 February 2006](https://webusers.imj-prg.fr/~bernhard.keller/publ/dgcat.pdf), §3.1, pp. 4–5, right DG modules and enriched Yoneda formula(1).
- Bertrand Toën, The homotopy theory of dg-categories and derived Morita theory, Inventiones mathematicae 167 (2007), 615–667, DOI 10.1007/s00222-006-0025-y; locators in the [arXiv:math/0408337v7 edition, 19 October 2006](https://arxiv.org/pdf/math/0408337v7), §3, pp. 11–12, representable modules and enriched functor/module model; use T^op for conventional right modules.
