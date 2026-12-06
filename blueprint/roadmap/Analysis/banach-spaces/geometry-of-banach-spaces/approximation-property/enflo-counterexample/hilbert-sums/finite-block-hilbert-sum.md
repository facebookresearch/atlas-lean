# Countable Hilbert sums of finite-dimensional blocks

For a family of normed additive commutative groups $(E_i)$, the $\ell^2$ sum consists of the families $x=(x_i)$ with summable squared norms, with $\|x\|=(\sum_i\|x_i\|^2)^{1/2}$. Coordinate projections are contractive and single-coordinate inclusions preserve norms. The sum is complete if the groups are complete. In particular this gives the Banach Hilbert sum of countably many finite-dimensional real Banach blocks, without requiring those blocks to carry inner products.

## Sources

- The mathlib Community, [lpSpace.lean at `fc4f59e5`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Lp/lpSpace.lean#L356-L375), `lp E 2`, the exponent-$2$ specialization.
- The mathlib Community, [lpSpace.lean at `fc4f59e5`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Lp/lpSpace.lean#L449-L458), `lp.norm_eq_tsum_rpow`.
- The mathlib Community, [lpSpace.lean at `fc4f59e5`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Lp/lpSpace.lean#L595-L602), `lp.norm_apply_le_norm`.
- The mathlib Community, [lpSpace.lean at `fc4f59e5`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Lp/lpSpace.lean#L1095-L1113), `lp.norm_single`.
- The mathlib Community, [lpSpace.lean at `fc4f59e5`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Lp/lpSpace.lean#L1347-L1362), `lp.completeSpace`.
- P. Enflo, [A counterexample to the approximation problem in Banach spaces](https://doi.org/10.1007/BF02392270), *Acta Mathematica* 130 (1973), 309–317, pp. 313–314, the ambient sum of the blocks $C(K_m)$.
