# A neighbourhood avoiding the other lattice points

Let $\Lambda=\mathbb Z\omega_1+\mathbb Z\omega_2\subset\mathbb C$, where $\omega_1$ and $\omega_2$ are linearly independent over $\mathbb R$. For every $x\in\mathbb C$, the set

$$
\mathbb C\setminus\bigl(\Lambda\setminus\{x\}\bigr)
$$

is a neighbourhood of $x$. In other words, some open disc centred at $x$ meets $\Lambda$ only at $x$ if $x\in\Lambda$, and not at all if $x\notin\Lambda$.

## Sources

- Mathlib, [`PeriodPair.compl_lattice_sdiff_singleton_mem_nhds`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Elliptic/Weierstrass.lean#L138 "PeriodPair.compl_lattice_sdiff_singleton_mem_nhds").
