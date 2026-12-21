# Moving a line derivative across a bilinear pairing

Let $E$ be a finite-dimensional real normed space with its Borel sets and additive Haar measure $μ$. For functions $f:E→F$ and $g:E→G$ between real normed spaces, fix a direction $v$ and a continuous bilinear map $B:F×G→W$ into a real normed space. Suppose $f_1$ gives the line derivative of $f$ in direction $v$ on the topological support of $g$, and $g_1$ gives that of $g$ on the topological support of $f$. If $B(f,g)$, $B(f_1,g)$ and $B(f,g_1)$ are integrable, then $∫ B(f,g_1)\,dμ=-∫ B(f_1,g)\,dμ$.

Source: Mathlib, [`integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/LineDeriv/IntegrationByParts.lean#L114 "integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable").
