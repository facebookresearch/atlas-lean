# Nearest-point criterion on a convex set

Let $F$ be a real inner product space, $K\subseteq F$ a convex set, $u\in F$ and $v\in K$. Then

$$
\|u-v\|=\inf_{w\in K}\|u-w\|
\quad\Longleftrightarrow\quad
\langle u-v,w-v\rangle\le 0\quad\text{for every }w\in K.
$$

The criterion tests a given candidate $v$. It does not assume that $K$ is closed or that $F$ is complete.

## Sources

- Mathlib, [`norm_eq_iInf_iff_real_inner_le_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Projection/Minimal.lean#L145-L226), with the real inner product space assumptions at lines 25–27.
