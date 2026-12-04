# Dependent products along exponentiable morphisms

Let $\mathcal C$ be a category, $f:X\to Y$, with functorial chosen pullbacks
along $f$. The structure of an exponentiable morphism supplies a functor
$\Pi_f:\mathcal C/X\to\mathcal C/Y$ right adjoint to the chosen pullback
$f^*:\mathcal C/Y\to\mathcal C/X$. Equivalently its data include the natural
bijections $\operatorname{Hom}_X(f^*B,A)\cong\operatorname{Hom}_Y(B,\Pi_fA)$,
with unit and counit satisfying both triangle identities. Only the chosen
pullbacks along this morphism are required, not a topos or every pullback.

## Sources

- Mathlib, `CategoryTheory.ExponentiableMorphism`, `Mathlib.CategoryTheory.LocallyCartesianClosed.ExponentiableMorphism`, lines 40–46 at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. [Pinned source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/LocallyCartesianClosed/ExponentiableMorphism.lean#L40).
