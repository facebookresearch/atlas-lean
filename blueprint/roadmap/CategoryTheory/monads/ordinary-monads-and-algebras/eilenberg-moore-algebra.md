# An algebra for an ordinary monad

For a monad $T$ on an ordinary category $\mathcal C$, a $T$-algebra consists of an object $A\in\mathcal C$ and a structure map $a:TA\to A$ such that $a\circ\eta_A=\mathrm{id}_A$ and $a\circ\mu_A=a\circ T(a)$. This native algebra structure specifies the carrier and action; its category and algebra morphisms are separate constructions.

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [fixed source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Algebra.lean), CategoryTheory.Monad.Algebra, lines 36–47.
