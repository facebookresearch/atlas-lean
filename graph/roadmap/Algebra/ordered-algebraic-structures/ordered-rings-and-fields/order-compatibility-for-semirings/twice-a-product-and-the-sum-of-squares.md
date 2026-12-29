# Twice a product is at most the sum of the squares

Let $R$ be a commutative semiring with a linear order. Assume that for all $u,v,c\in R$:

- if $u\le v$, there is a $d\in R$ with $v=u+d$;
- $c+u\le c+v$ if and only if $u\le v$;
- if $0<c$ and $u<v$, then $uc<vc$.

Then for all $a,b\in R$,

$$
2ab\le a^2+b^2.
$$

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [ambient semiring and order](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Unbundled/Basic.lean#L674-L676) and [`two_mul_le_add_sq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Unbundled/Basic.lean#L689-L693).
