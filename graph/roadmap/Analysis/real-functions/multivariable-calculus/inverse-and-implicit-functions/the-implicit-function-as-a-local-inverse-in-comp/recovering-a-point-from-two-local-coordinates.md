# Recovering a point from two local coordinates

Let $E,F,G$ be complete normed spaces over a nontrivially normed field. Suppose $f:E\to F$ and $g:E\to G$ have strict derivatives at $a\in E$. Assume both derivatives are surjective and their kernels are complementary: each vector in $E$ is uniquely a sum of one vector from each kernel. Mathlib defines its implicit function by applying the inverse of the local homeomorphism $x\mapsto(f(x),g(x))$ to a pair $(y,z)$, giving a function $F\to G\to E$. Near $(f(a),g(a))$ this recovers a point with coordinates $y,z$; no global inverse property is asserted outside the local chart. Zero spaces are not excluded: if $F$ is zero, the first coordinate carries no information.

Source: Mathlib, [`ImplicitFunctionData.implicitFunction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Implicit.lean#L159 "ImplicitFunctionData.implicitFunction").
