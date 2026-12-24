# A left inverse for the outer derivative recovers the inner derivative

Let $E,F,G$ be normed spaces over a nontrivially normed field. Let $g:E→F$ be continuous at $a$, let $f:F→G$ have Fréchet derivative $A$ at $g(a)$, and let $h:E→G$ have Fréchet derivative $H$ at $a$. Suppose $f(g(x))=h(x)$ throughout some neighbourhood of $a$. If $L:G→F$ is continuous linear and $L(A(v))=v$ for all $v∈F$, then $g$ has Fréchet derivative $L∘H$ at $a$.

Source: Mathlib, [`HasFDerivAt.of_comp_of_leftInverse`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/OfCompLeft.lean#L92 "HasFDerivAt.of_comp_of_leftInverse").
