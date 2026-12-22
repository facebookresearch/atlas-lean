# The Kleisli category of a monad

For a monad $T$ on a category $C$, write $\eta$ for its unit and $\mu$ for its multiplication. Then the Kleisli category has the objects of $C$ and arrows $X\to Y$ given by maps $X\to T Y$ in $C$. The identity is $\eta_X$; the composite of $f:X\to TY$ and $g:Y\to TZ$ is $\mu_Z\circ T(g)\circ f$.

Source: Mathlib, [`CategoryTheory.Kleisli.category`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Kleisli.lean#L79 "CategoryTheory.Kleisli.category").
