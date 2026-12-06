# Uniform bounds for unconditional suppression projections

Let $b=(e_i)_{i\in I}$ be an unconditional Schauder basis in a complete normed space over a nontrivially normed field, with coordinates $f_i$. The continuous linear maps $P_Ax=\sum_{i\in A} f_i(x)e_i$ for finite $A\subset I$ are finite-rank projections. There is one real constant $C$ such that $\|P_A\|\le C$ for every finite $A$. The composition $P_AP_B$ is $P_{A\cap B}$ and the range of $P_A$ has dimension $|A|$.

## Sources

- The mathlib Community, [Bases.lean at `fc4f59e5`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Bases.lean#L152-L202), `GeneralSchauderBasis.proj`, `proj_comp` and `finrank_range_proj`.
- The mathlib Community, [Bases.lean at `fc4f59e5`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Bases.lean#L224-L240), `UnconditionalSchauderBasis.exists_norm_proj_le`.
