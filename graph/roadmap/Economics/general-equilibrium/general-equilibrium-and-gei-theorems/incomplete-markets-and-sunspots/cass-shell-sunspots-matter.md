# Cass-Shell sunspot ineffectivity and effectivity

With complete contingent markets open to everyone, sunspots cannot affect equilibrium allocations; when some agents cannot trade before the sunspot is realized, sunspot equilibria can exist.

**Setting.** A sunspot economy with finitely many goods, households with strictly concave, strictly increasing utilities $u^h$, common probabilities $\pi_\sigma>0$, and $\sigma$-independent endowments $e^h\gg 0$.

**Theorem (Cass and Shell 1983).** (i) If every household trades on complete markets for $\sigma$-contingent goods before $\sigma$ is realized, every competitive equilibrium allocation is $\sigma$-invariant. (ii) There exist economies with restricted participation, in which some households cannot trade contingent claims before $\sigma$ is realized, having sunspot equilibria.

**Proof idea for (i).** Given an equilibrium allocation $x$, the averaged allocation $\bar x^h=\sum_\sigma\pi_\sigma x^h_\sigma$ is feasible in every state, and strict concavity gives

$$
u^h(\bar x^h)\ge\sum_{\sigma}\pi_\sigma u^h(x^h_\sigma),
$$

strictly for every household whose consumption varies with $\sigma$, contradicting the Pareto optimality of complete-market equilibria unless $x$ is $\sigma$-invariant.

## Depends on

- [Sunspot economy with extrinsic uncertainty](sunspot-economy-extrinsic-uncertainty.md)

## Proof depends on

None.

## Expansion

- Part (i): apply the first welfare theorem in the contingent-commodity economy together with the Jensen inequality above.
- Part (ii): construct an overlapping-generations style economy in which unborn households trade only on spot markets after $\sigma$ is realized.
- Exhibit equilibria whose spot prices and allocations differ across $\sigma$ and verify optimality and market clearing.

## Sources

- [Cass, D. and Shell, K. (1983). Do Sunspots Matter? Journal of Political Economy 91, 193-227.](https://doi.org/10.1086/261139)
