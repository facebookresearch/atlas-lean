# Multiplicity after multiplication by a power of the base

Let $b>1$ be an integer, not necessarily prime. For each positive integer $m$, let $v_b(m)$ be the largest nonnegative integer $j$ such that $b^j$ divides $m$. For every such $m$ and every integer $k\geq 0$,

$$
v_b(b^k m)=v_b(m)+k.
$$

## Sources

- Mathlib: [`multiplicity_base_pow_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/PadicValNat.lean#L139 "multiplicity_base_pow_mul").
