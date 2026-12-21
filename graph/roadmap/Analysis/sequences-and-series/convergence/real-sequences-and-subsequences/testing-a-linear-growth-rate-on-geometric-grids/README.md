# Testing a linear growth rate on geometric grids

Let $u:ℕ→ℝ$ be nondecreasing, and suppose $c_k>1$ with $c_k→1$. If, for each $k$, $u(⌊c_k^n⌋)/⌊c_k^n⌋→L$ as $n→∞$, then $u(n)/n→L$.

## Idea

A fixed geometric grid leaves gaps. Taking ratios $c_k$ arbitrarily close to one and using monotonicity bounds intermediate values by grid values on either side.

## Statements

- [From floored powers to the full sequence](from-floored-powers-to-the-full-sequence.md) (`tendsto_div_of_monotone_of_tendsto_div_floor_pow`)
