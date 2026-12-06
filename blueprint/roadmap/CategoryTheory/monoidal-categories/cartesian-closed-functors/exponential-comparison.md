# Exponential comparison transformation

Let $\mathcal C,\mathcal D$ be categories in the same hom-universe, each with a chosen
cartesian monoidal structure and a closed structure for the left tensor functors. Let
$F:\mathcal C\to\mathcal D$ preserve binary products, and fix $A\in\mathcal C$.

The **exponential comparison** is the natural transformation in $B$

$$
\chi_A:F(B^A)\longrightarrow(FB)^{FA}.
$$

Its component at $B$ is the transpose of

$$
FA\times F(B^A)\xrightarrow{\mathrm{prodComparison}^{-1}}
F(A\times B^A)\xrightarrow{F\mathrm{ev}}FB.
$$

Thus it uses the inverse canonical product comparison, not an arbitrary isomorphism between
product objects. No adjoint, fully faithful or terminal-preservation hypothesis on $F$ is
part of this construction.

## Sources

- Mathlib, [`CategoryTheory.expComparison`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Closed/Functor.lean#L78 "CategoryTheory.expComparison"),
  `Mathlib.CategoryTheory.Monoidal.Closed.Functor`.
