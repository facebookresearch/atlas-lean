# Right Kan extension along an admissible span subcategory

Let C be an infinity-category, m contain equivalences and be closed under composition and base change, and let C_0⊂C be full and closed under m-maps into its objects. For a functor F:Span(C_0,all,m)→D, a right Kan extension to Span(C,all,m) exists exactly when F|_(C_0^op) has a right Kan extension to C^op. The latter is the restriction of the former, whenever either exists. All indexing categories and required limits are taken in a fixed enclosing universe.

## Proof sketch

For each X, take the backward-arrow comma category with objects Y∈C_0 and Y→X in C, equivalently (C_0^op)×_(C^op)(C^op)_(X/). Its inclusion in the outgoing span comma category has a right adjoint that forgets the forward m-leg of X←U→Y. The m-closure keeps U in C_0. The inclusion is therefore coinitial, so the pointwise limit formulas agree. Pointwise right Kan extension proves both existence and the restriction identity.

## Depends on

- [Infinity-category of spans](span-infinity-category.md)
- [Pointwise right Kan extension](../../../adjunctions-and-kan-extensions/infinity-kan-extensions/pointwise-right-kan-extension.md)

## Proof depends on

- [Cofinal reindexing preserves infinity-categorical colimits](../../../adjunctions-and-kan-extensions/infinity-kan-extensions/cofinality-colimit-invariance.md)

## Sources

- Tom Bachmann and Marc Hoyois, Norms in motivic homotopy theory, Astérisque 425 (2021), DOI 10.24033/ast.1147; locators in the [author copy dated 28 May 2020](https://hoyois.app.uni-regensburg.de/papers/norms.pdf), Proposition C.18, pp. 112–113, outgoing-comma inclusion, right adjoint and coinitiality proof.
