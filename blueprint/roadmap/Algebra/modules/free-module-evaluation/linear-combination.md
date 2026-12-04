# Finite-support evaluation over an arbitrary semiring

Let $R$ be a semiring, $M$ an additive commutative monoid with an $R$-module structure, and $v:I\to M$ an arbitrary family. The native linear map from finitely supported coefficient functions to $M$ sends $c:I\to_0R$ to $\sum_i c_i v_i$. The sum is finite because of the coefficient support. No finite index set, linear independence, commutative scalar multiplication or field hypothesis is required.

## Sources

- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [fixed source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean), Finsupp.linearCombination, lines 52–54 and its full implementation.
