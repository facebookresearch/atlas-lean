# A monad on an ordinary category

For an ordinary category $\mathcal C$, a monad is an endofunctor $T:\mathcal C\to\mathcal C$ with natural transformations $\eta:\mathrm{id}_{\mathcal C}\to T$ and $\mu:T^2\to T$. They satisfy $\mu_X\circ T(\mu_X)=\mu_X\circ\mu_{TX}$ and $\mu_X\circ\eta_{TX}=\mathrm{id}_{TX}=\mu_X\circ T(\eta_X)$ for every object $X$. The native structure includes the entire functor, the two natural transformations and these laws.

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [fixed source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Basic.lean), CategoryTheory.Monad, lines 31–47.
