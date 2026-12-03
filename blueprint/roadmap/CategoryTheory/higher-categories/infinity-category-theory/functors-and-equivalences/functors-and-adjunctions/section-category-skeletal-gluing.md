# Skeletal gluing for sections

Let a subcategory M of the ambient infinity-category of categories have small limits
created there, be closed under Fun(Δ¹,−), and detect its functor morphisms into arrow
categories by both endpoint evaluations. For a U-small cocartesian fibration with fibers
and transports in M, its section category is in M, and morphisms into it are detected
vertexwise.

## Proof sketch

Express sections over the base as the inverse limit of sections over its finite skeleta.
Simplicial cell attachment becomes a homotopy pullback of section categories. Products
handle collections of cells; inner-horn restriction reduces the simplex case to the
interval case. Over an interval, sections are the pullback X_0→X_1←Fun(Δ¹,X_1), using
evaluation at the source endpoint. The hypotheses on M give the result. Imposing
specified cocartesian edges is another pullback against the subcategory of equivalence
arrows. For the Cartesian variant take opposites of the fibration and replace M by its
preimage under the opposition autoequivalence of Cat∞; this does not assume that an
accessible category has an accessible opposite.

## Depends on

- [Cartesian fibration of quasi-categories](../fibrations-and-straightening/cartesian-fibration.md)
- [Cocartesian fibrations classify covariant category-valued diagrams](../fibrations-and-straightening/cocartesian-fibration-classification.md)

## Proof depends on

- [Colimits in functor infinity-categories are pointwise](../../limits-and-kan-extensions/pointwise-functor-colimits.md)
- [Limits from products and pullbacks](../../../../limits-and-colimits/infinity-categorical-limits/limits-from-products-and-pullbacks.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Lemma 5.4.7.15 and Proposition 5.4.7.11 with Remark 5.4.7.14; full skeletal/inner-horn proof, pp449–452.
