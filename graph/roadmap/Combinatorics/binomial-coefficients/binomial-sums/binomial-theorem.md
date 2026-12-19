# Binomial theorem in a commutative semiring

Let $x$ and $y$ belong to a commutative semiring $R$. For every integer $n\ge 0$,

$$
(x+y)^n=\sum_{j=0}^{n} x^j y^{n-j}\binom{n}{j}.
$$

Each binomial coefficient denotes its image in $R$ under the natural map from $\mathbb N$. A zeroth power is $1$, even when the base is $0$.

## Sources

- The mathlib Community, *mathlib4*, [`add_pow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Sum.lean#L76-L78).
