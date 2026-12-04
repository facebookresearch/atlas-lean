# Comonads

Let $\mathcal C$ be a category. A **comonad** on $\mathcal C$ is an endofunctor
$G:\mathcal C\to\mathcal C$ together with natural transformations $\varepsilon:G\Rightarrow1$, the
counit, and $\delta:G\Rightarrow G\circ G$, the comultiplication, such that for every object $X$

$$
G(\delta_X)\circ\delta_X=\delta_{GX}\circ\delta_X,\qquad
\varepsilon_{GX}\circ\delta_X=1_{GX},\qquad G(\varepsilon_X)\circ\delta_X=1_{GX}
$$

(coassociativity and the two counit laws). The endofunctor, the counit and the comultiplication
are data, not a property of the functor. The object universe of $\mathcal C$ and the universe of
its hom-sets are independent.

## Sources

- Mathlib, [`CategoryTheory.Comonad`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Basic.lean#L55 "CategoryTheory.Comonad"),
  `Mathlib.CategoryTheory.Monad.Basic`, lines 48–64, at the pinned revision.
