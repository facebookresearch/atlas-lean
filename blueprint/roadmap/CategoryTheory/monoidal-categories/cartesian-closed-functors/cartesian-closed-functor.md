# Cartesian closed functor

Let $\mathcal C,\mathcal D$ be categories in the same hom-universe, each with a chosen
cartesian monoidal structure and a closed structure for the left tensor functors. Let
$F:\mathcal C\to\mathcal D$ preserve binary products.

A **cartesian closed functor**, in the sense of `MonoidalClosedFunctor`, is one for which
every natural exponential comparison

$$
\chi_A:F(B^A)\longrightarrow(FB)^{FA}
$$

is an isomorphism, for all $A\in\mathcal C$ (naturally in $B$). The comparison is the
transpose of evaluation using the inverse canonical product comparison of $F$. The class
asserts invertibility of these transformations; no adjoint or fully faithful hypothesis is
required.

## Sources

- Mathlib, [`CategoryTheory.MonoidalClosedFunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Closed/Functor.lean#L125 "CategoryTheory.MonoidalClosedFunctor"),
  `Mathlib.CategoryTheory.Monoidal.Closed.Functor`.
