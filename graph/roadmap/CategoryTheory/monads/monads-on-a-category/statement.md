# Monads on a category

A monad on $C$ is an endofunctor $T$, a natural unit $\eta:1_C\to T$ and a natural multiplication $\mu:T^2\to T$. Here $1_C$ is the identity functor and $T^2=T\circ T$. At an object $X$, flattening three layers using $T\mu_X$ or $\mu_{TX}$ and then $\mu_X$ gives the same map. Both $\mu_X\circ T\eta_X$ and $\mu_X\circ\eta_{TX}$ equal the identity of $TX$.

Source: Mathlib, [`CategoryTheory.Monad`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Basic.lean#L39 "CategoryTheory.Monad").
