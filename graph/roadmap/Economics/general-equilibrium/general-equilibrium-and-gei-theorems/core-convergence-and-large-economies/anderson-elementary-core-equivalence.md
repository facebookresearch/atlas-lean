# Anderson elementary core equivalence theorem

Anderson gave an elementary finite-economy core theorem: every core allocation is supported by a price at which average budget violations and average expenditure gaps are bounded by a constant over the number of agents, without convexity.

**Setting.** A finite exchange economy with $n$ agents and $\ell$ commodities. Agent $i$ has consumption set $\mathbb{R}^{\ell}_{+}$, endowment $e_i\in\mathbb{R}^{\ell}_{+}$, and an irreflexive strict preference $\succ_i$ that is weakly monotone: $y\gg x$ implies $y\succ_i x$. No convexity, transitivity or continuity is assumed. Let $\Delta$ be the price simplex and

$$
M=\max\Big\{\Big\|\sum_{i\in S}e_i\Big\|_\infty:S\subseteq\{1,\dots,n\},\ |S|\le\ell\Big\}.
$$

**Theorem (Anderson 1978).** If $x$ is in the core, there is $p\in\Delta$ with

$$
\sum_{i=1}^{n}|p\cdot(x_i-e_i)|\le 4M\quad\text{and}\quad\sum_{i=1}^{n}\Big|\inf\{p\cdot(y-e_i):y\succ_i x_i\}\Big|\le 2M .
$$

Dividing by $n$, the average deviations from budget balance and from expenditure minimization are $O(M/n)$, which tends to zero when endowments are uniformly bounded.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Let $\Gamma_i=\{y-e_i:y\succ_i x_i\}\cup\{0\}$; the core property implies that $\sum_i\Gamma_i$ does not meet $-\mathbb{R}^{\ell}_{++}$.
- By the Shapley-Folkman theorem, each point of $\operatorname{co}\sum_i\Gamma_i$ is a sum where at most $\ell$ terms come from convex hulls, so the convex hull lies within $M$ of avoiding the negative orthant.
- Separate $\operatorname{co}\sum_i\Gamma_i$ from a shifted negative orthant by $p\in\Delta$ and use weak monotonicity to convert the separation into the two summed bounds.

## Sources

- [Anderson (1978), An Elementary Core Equivalence Theorem, Econometrica 46, 1483-1487](https://doi.org/10.2307/1913840)
