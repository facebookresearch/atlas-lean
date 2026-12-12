# Sunspot economy with extrinsic uncertainty

A sunspot economy adds a random signal that affects no endowment, preference or technology; sunspots matter when equilibrium allocations nevertheless vary with the signal.

**Setting.** Let $\Sigma=\{1,\dots,S\}$, $S\ge 2$, be a set of extrinsic states with probabilities $\pi_\sigma>0$. An economy has households $h$ with consumption sets, endowments and utilities $u^h$ that do not depend on $\sigma$; household $h$ evaluates a state-contingent plan $(x^h_\sigma)_{\sigma\in\Sigma}$ by

$$
U^h\big((x^h_\sigma)_\sigma\big)=\sum_{\sigma\in\Sigma}\pi_\sigma\,u^h(x^h_\sigma).
$$

The market structure (complete contingent claims, restricted participation, spot markets, or sequential trade) is part of the data.

**Definition (sunspot equilibrium).** A competitive equilibrium of the economy with extrinsic uncertainty is a sunspot equilibrium if its allocation is not $\sigma$-invariant, that is $x^h_\sigma\neq x^h_{\sigma'}$ for some household $h$ and states $\sigma,\sigma'$. Sunspots do not matter if every equilibrium allocation is $\sigma$-invariant.

**Stationary version.** In an infinite-horizon economy, let $(\sigma_t)$ be a Markov chain on $\Sigma$ with transition matrix $\Pi$. A stationary sunspot equilibrium is an equilibrium in which prices and allocations at $t$ are functions of $\sigma_t$ alone, not all constant across states.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Cass, D. and Shell, K. (1983). Do Sunspots Matter? Journal of Political Economy 91, 193-227.](https://doi.org/10.1086/261139)
