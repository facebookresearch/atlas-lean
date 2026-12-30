# Self-pairing as a squared seminorm

Let $E$ be a seminormed vector space over $K=\mathbb R$ or $\mathbb C$. Let $B$ be a Hermitian form on $E$, conjugate-linear in the first argument and linear in the second, with $\operatorname{Re} B(x,x)=\|x\|^2$ for all $x\in E$. Then the full scalar identity holds for every $x\in E$:

$$
B(x,x)=\|x\|^2 \quad\text{in } K.
$$

Here the real seminorm is viewed as a scalar in $K$. The seminorm may vanish on nonzero vectors.

## Sources

- Mathlib, [self-pairing in the scalar field](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Basic.lean#L211-L212 "inner_self_eq_norm_sq_to_K"), with the [seminorm and Hermitian form conventions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Defs.lean#L101-L119 "InnerProductSpace").
