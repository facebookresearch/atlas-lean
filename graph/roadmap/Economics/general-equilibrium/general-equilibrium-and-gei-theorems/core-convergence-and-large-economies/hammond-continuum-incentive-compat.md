# Hammond incentive compatibility in continuum economies

Hammond showed that in a continuum economy an anonymous allocation rule is individually incentive compatible exactly when agents choose from a common budget set, and that efficient such rules are Walrasian with type-independent lump-sum transfers.

**Setting.** A continuum of agents with private types $\theta\in\Theta$, distributed by a probability measure $\nu$ on a measurable space $\Theta$; type $\theta$ has a complete, transitive, continuous, strictly monotone preference $\succsim_\theta$ on $\mathbb{R}^{\ell}_{+}$, and all agents have the same observable endowment $\bar\omega\in\mathbb{R}^{\ell}_{++}$. An anonymous allocation rule is a measurable $x:\Theta\to\mathbb{R}^{\ell}_{+}$ with $\int_\Theta x\,d\nu\le\bar\omega$. Because each agent is negligible, a report does not affect the distribution. The rule is individually incentive compatible if $x(\theta)\succsim_\theta x(\theta')$ for all $\theta,\theta'\in\Theta$.

**Theorem (Hammond 1979).**

- $x$ is individually incentive compatible if and only if there is a set $B\subseteq\mathbb{R}^{\ell}_{+}$ such that, for every $\theta$, $x(\theta)$ is $\succsim_\theta$-maximal in $B$; one can take $B=\{x(\theta):\theta\in\Theta\}$.
- If the interior Pareto efficient allocation has a common supporting price $p\gg0$, then it has a common-budget implementation at $p$ if its expenditures $p\cdot x(\theta)$ are equal almost everywhere. Under locally nonsatiated preferences this equality is also necessary for that implementation. Writing the common expenditure as $w$, we have

$$
x(\theta)\ \text{is}\ \succsim_\theta\text{-maximal in}\ \{z\in\mathbb{R}^{\ell}_{+}:p\cdot z\le w\}\quad\text{for}\ \nu\text{-a.e.}\ \theta .
$$

So efficient incentive-compatible rules are Walrasian equilibria with a lump-sum transfer $w-p\cdot\bar\omega$ that does not depend on type.

## Depends on

None.

## Proof depends on

None.

## Expansion

- The budget-set characterization is a direct translation of the incentive constraints, using $B$ equal to the range of $x$.
- Efficiency with smooth convex preferences forces a common supporting price $p$ at $\nu$-almost every bundle, since otherwise positive-measure groups could trade.
- Combine incentive compatibility with the common price to show all chosen bundles lie on one budget hyperplane $p\cdot z=w$, giving the Walrasian form.

## Sources

- [Hammond (1979), Straightforward Individual Incentive Compatibility in Large Economies, Review of Economic Studies 46, 263-282](https://doi.org/10.2307/2297050)
