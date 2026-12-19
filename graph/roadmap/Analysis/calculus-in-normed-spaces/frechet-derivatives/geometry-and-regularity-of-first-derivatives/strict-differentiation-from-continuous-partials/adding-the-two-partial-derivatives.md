# Adding the two partial derivatives

Let $E_1,E_2,F$ be normed spaces over a real- or complex-like normed field. Suppose a map $f:E_1×E_2→F$ has both partial Fréchet derivatives throughout a neighbourhood of $u$, and each partial derivative, as a function of both inputs, is continuous at $u$. Then $f$ has a strict derivative at $u$: it sends $(h,k)$ to $D_1f(u)h+D_2f(u)k$.

Source: Mathlib, [`hasStrictFDerivAt_uncurry_coprod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Partial.lean#L62 "hasStrictFDerivAt_uncurry_coprod").
