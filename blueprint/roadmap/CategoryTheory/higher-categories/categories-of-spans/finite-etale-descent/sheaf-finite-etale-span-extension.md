# A sheaf of commutative monoids extends to locally split spans

Let C be a small extensive infinity-category with a topology t, and let m contain fold maps and be closed under composition and base change. Assume t-sheaves send finite coproducts to products and every map in m is t-locally a finite sum of fold maps. For any infinity-category D with finite products, a t-sheaf F:C^op→CAlg(D) extends uniquely to F̂:Span(C,all,m)→CAlg(D). The extension is the right Kan extension from C^op×Fin_*, from C^op×Span(Fin), and from Span(C,all,fold).

## Proof sketch

First identify commutative monoids with product-preserving functors on finite-set spans. The fold-span tensor construction is universal for separately product-preserving functors; then the locally split span descent theorem gives the unique extension. Apply the commutative-monoid construction twice and use CAlg(CAlg(D))≃CAlg(D).

## Depends on

- [Infinity-category of spans](span-infinity-category.md)
- [Extensive infinity-category](extensive-infinity-category.md)
- [Symmetric monoidal infinity-category](../../../monoidal-categories/higher-algebra/derived-morita-theory/monoidal-categories-and-algebras/symmetric-monoidal-infinity-category.md)
- [Pointwise right Kan extension](../../../adjunctions-and-kan-extensions/infinity-kan-extensions/pointwise-right-kan-extension.md)

## Expansion

- Expand the three original proof inputs separately: finite-set spans and commutative monoids (C.1), fold spans and separately product-preserving functors (C.5), and sheaf descent for locally split spans (C.11). The exact C.13 hypotheses and all right Kan extension descriptions remain part of this theorem.

## Sources

- Tom Bachmann and Marc Hoyois, Norms in motivic homotopy theory, Astérisque 425 (2021), DOI 10.24033/ast.1147; locators in the [author copy dated 28 May 2020](https://hoyois.app.uni-regensburg.de/papers/norms.pdf), Corollary C.13, p. 111, hypotheses, all three right Kan descriptions, and proof via Propositions C.1, C.5 and C.11.
