# The derivative of a pointwise limit under uniform derivative convergence

Let $K$ be a nontrivially normed field whose normed-field structure is that of the real or complex scalars, $E$ a normed $K$-space, and $L$ a nontrivial filter on an index set $I$. Let $f_i,u_i,g,v:K→E$, where $i∈I$ indexes the first two families. Suppose $u_i$ converges uniformly on $K$ to $v$ along $L$, and eventually in $i$ the derivative of $f_i$ exists and equals $u_i$ at every point. If $f_i(x)$ tends to $g(x)$ along $L$ for every $x$, then $g$ has derivative $v(x)$ at each $x∈K$.

Source: Mathlib, [`hasDerivAt_of_tendstoUniformly`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/UniformLimitsDeriv.lean#L515 "hasDerivAt_of_tendstoUniformly").
