# Distance in a finite $\ell_1$ product

Let $I$ be a finite index set. For each $i\in I$, let $E_i$ be a seminormed additive commutative group with distance $d_i$. Give $\prod_{i\in I} E_i$ the $\ell_1$ seminorm. For any two elements $x$ and $y$ of this product, the induced distance is

$$
d(x,y)=\sum_{i\in I} d_i(x_i,y_i).
$$

For an empty index set the sum is zero.

## Sources

- The Mathlib Community, *mathlib4*, [`PiLp.dist_eq_of_L1`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Lp/PiLp.lean#L779-L780), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
