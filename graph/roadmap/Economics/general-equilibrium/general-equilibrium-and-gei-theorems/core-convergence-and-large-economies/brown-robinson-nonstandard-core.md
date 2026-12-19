# Brown-Robinson nonstandard exchange economies

Brown and Robinson used nonstandard analysis to model a large economy as a hyperfinite set of agents and proved that every core allocation is near-Walrasian for almost all agents under a Loeb counting measure.

**Setting.** Work in a nonstandard extension of the reals. An exchange economy has a hyperfinite set $A$ of agents, $|A|=H$ an infinite hypernatural, and $\ell$ standard commodities. Agent $a$ has a standard-continuous, monotone internal preference $\succ_a$ on $^{*}\mathbb{R}^{\ell}_{+}$ and endowment $e_a\in{}^{*}\mathbb{R}^{\ell}_{+}$, with $\frac{1}{H}\sum_{a\in A}e_a$ finite and not infinitesimal in every coordinate, and with endowments S-integrable (no infinitesimal fraction of agents holds a non-infinitesimal share). Let $L$ be the Loeb measure induced by normalized counting measure, and write $u\approx v$ when $u-v$ is infinitesimal.

**Theorem (Brown and Robinson 1975).** If $x$ is in the core, there is a standard price $p\in\Delta$ such that for $L$-almost every agent $a$

$$
p\cdot x_a\approx p\cdot e_a\quad\text{and}\quad y\succ_a x_a\ \Longrightarrow\ p\cdot y\gtrsim p\cdot e_a ,
$$

where $u\gtrsim v$ means $u\ge v$ or $u\approx v$. Taking standard parts recovers core equivalence for atomless economies and core convergence for large finite economies.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Form the hyperfinite sum of the sets of improving net trades and show by the core property that it avoids the strictly negative orthant.
- Apply the transferred Shapley-Folkman theorem: dividing by $H$, the convex hull differs from the set by an infinitesimal, so a standard separating price $p$ exists.
- Use S-integrability and monotonicity to turn the separation into infinitesimal budget and expenditure gaps for Loeb-almost every agent.

## Sources

- [Brown and Robinson (1975), Nonstandard Exchange Economies, Econometrica 43, 41-56](https://doi.org/10.2307/1913412)
