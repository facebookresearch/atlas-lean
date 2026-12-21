# Right derivation along a localization

Let $L:C\to D$ localize a class $W$ of arrows of $C$ and let $F:C\to H$. A functor $G:D\to H$ with $\alpha:F\to GL$ is right derived if it is a left Kan extension: for each functor $K:D\to H$, every natural transformation $F\to KL$ factors uniquely through $\alpha$ by a natural transformation $G\to K$.

Source: Mathlib, [`CategoryTheory.Functor.IsRightDerivedFunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/Derived/RightDerived.lean#L53 "CategoryTheory.Functor.IsRightDerivedFunctor").
