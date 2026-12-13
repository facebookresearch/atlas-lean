# Grossman–Hart–Moore property rights theory of the firm

In the [Hart–Moore property-rights model](hart-moore-property-rights-model.md), under its standing assumptions, the following hold.

1. For every ownership allocation $\alpha$, the equilibrium investments satisfy $e_i(\alpha)\le e_i^*$ for every agent $i$, where $e^*$ is the first best.

2. If ownership of a nonempty set of assets moves from a single agent $j$ to an agent $i\ne j$ (with all other agents' asset sets unchanged), then at every investment profile $e$ the marginal private return $\partial\pi_i(\alpha\mid e)/\partial e_i$ of agent $i$ does not fall and the marginal private return $\partial\pi_j(\alpha\mid e)/\partial e_j$ of agent $j$ does not rise.

3. If two assets are independent and there are at least two agents, there exists an optimal ownership allocation in which the two assets are owned by different agents. If two assets are strictly complementary, there exists an optimal ownership allocation in which both are owned by the same agent.

4. If an agent is indispensable to an asset, there exists an optimal ownership allocation in which that agent owns the asset. If an agent is essential, there exists an optimal ownership allocation in which that agent owns all the assets.

## Depends on

- [Hart–Moore property-rights model](hart-moore-property-rights-model.md)

## Expansion

A proof must work with the value functions $V(S,B\mid e)$, their superadditivity and the ordering of marginal returns across coalitions and asset sets. It must show:

- (Item 1.) Each agent's marginal private return $\sum_{S\ni i}p(S)\,v^i\bigl(S,\alpha(S)\mid e\bigr)$ is a convex combination of marginal returns bounded above by the social marginal return $v^i(I,K\mid e)$, and complementarity of investments yields underinvestment $e_i(\alpha)\le e_i^*$ (Hart and Moore 1990; MIT Working Paper No. 495, May 1988, Section 2, Proposition 0).
- (Item 2.) When assets move from a single owner $j$ to $i$, every coalition containing both $i$ and $j$ keeps its exact asset set; every coalition containing $i$ and not $j$ gains those assets, so $\partial\pi_i/\partial e_i$ does not fall; and every coalition containing $j$ and not $i$ loses those assets, so $\partial\pi_j/\partial e_j$ does not rise.
- (Items 3 and 4.) Each ownership conclusion follows by constructing a one-owner reassignment that weakly raises every agent's marginal private return (hence weakly raising equilibrium investments and total surplus by complementarity): transferring an indispensable asset to $i$ leaves coalitions without $i$ unchanged in marginal return and expands coalitions with $i$ (Hart and Moore 1990; MIT Working Paper No. 495, May 1988, Section 3, Proposition 5; repeated for an essential agent); assigning both strictly complementary assets to the owner of one of them leaves coalitions without that owner unchanged in marginal return and expands coalitions with that owner (Hart and Moore 1990; MIT Working Paper No. 495, May 1988, Section 3, Proposition 7); and splitting two independent assets owned by the same agent $i$ by giving one to $j\ne i$ leaves coalitions containing $i$ unchanged in marginal return (since $i$ retains the other asset) while expanding coalitions containing $j$ and not $i$.

## Sources

- Oliver Hart and John Moore, "Property Rights and the Nature of the Firm", *Journal of Political Economy* 98(6):1119–1158, 1990, [doi:10.1086/261729](https://doi.org/10.1086/261729), the general control-structure model (in the earlier MIT Department of Economics Working Paper No. 495, May 1988, these are Section 2, Proposition 0 and Section 3, Propositions 5 and 7, whose proofs preserve one-owner allocations).
- Oliver Hart, *Firms, Contracts, and Financial Structure*, Oxford University Press, 1995, Chapter 2 (the two-agent one-owner benchmark, including independent assets).
- Patrick Bolton and Mathias Dewatripont, *Contract Theory*, MIT Press, 2005, Chapter 11 (incomplete contracts and property rights).
- Sanford J. Grossman and Oliver D. Hart, "The Costs and Benefits of Ownership: A Theory of Vertical and Lateral Integration", *Journal of Political Economy* 94(4):691–719, 1986, [doi:10.1086/261404](https://doi.org/10.1086/261404).
