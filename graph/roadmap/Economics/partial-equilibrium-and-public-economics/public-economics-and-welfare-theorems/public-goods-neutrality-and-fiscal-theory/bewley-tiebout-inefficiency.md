# Bewley critique of Tiebout equilibrium

With finitely many jurisdictions supplying pure public goods financed by head taxes, free mobility and locally optimal budgets do not secure efficiency: equilibria can duplicate public goods wastefully. Whether an equilibrium exists depends on how mixed jurisdictions set their budgets and which moves are allowed; Bewley also gives examples without one.

**Setting.** Jurisdictions $j=1,\dots,J$, $J\ge2$, host an atomless population of total mass one; consumers of a finite set of types have income $y>0$ and utility $u_\ell(x,G)$, continuous, strictly increasing and strictly quasiconcave. A pure public good $G_j\ge0$ costs $G_j$ regardless of population and is financed by a head tax $G_j/n_j$ on the mass $n_j>0$ of residents of $j$. A Tiebout equilibrium is a list $(n_j,G_j)$ for the occupied jurisdictions such that every consumer lives in a jurisdiction maximizing $u_\ell(y-G_k/n_k,G_k)$ over occupied $k$, and each $G_j$ maximizes the common utility of residents of $j$ when residents are identical. An allocation is Pareto optimal if no feasible reassignment of consumers, public goods and private consumption makes everyone weakly and someone strictly better off.

**Theorem (Bewley 1981).**

1. Let all consumers be identical with utility $u$ and $J=2$. Assume that the maximizer $G^\circ$ of $u(y-2G,G)$ over $0\le G\le y/2$ is positive; it can be zero, for example for $y=1$ and $u(x,G)=\log(1+x)+\tfrac12\log(1+G)$. Then $n_1=n_2=\tfrac12$ and $G_1=G_2=G^\circ$ is a Tiebout equilibrium that is not Pareto optimal: concentrating everyone in one jurisdiction with the same public good lets every consumer consume $y-G^\circ>y-2G^\circ$.
2. With the definition above an equilibrium always exists, also with several types of consumers: everyone in one jurisdiction. So Bewley's examples without equilibrium cannot be stated with it. They need a budget rule for mixed jurisdictions and a rule for the admissible moves or the entry of jurisdictions, as in the source.

## Expansion

- Item 1: check mobility, as both jurisdictions offer identical bundles and a single atomless consumer does not move taxes, and budget optimality by definition of $G^\circ$.
- Item 1: exhibit the Pareto improvement by merging, using strict monotonicity of $u$ in $x$.
- Item 2: with one occupied jurisdiction there is nowhere else to live, and the budget condition binds only when all consumers are identical. In that case a best $G\in[0,y]$ for $u(y-G,G)$ exists by compactness.
- A separate question for the richer model of the source: fix its budget rule for mixed jurisdictions and its rule for admissible moves or entry. Then construct a two-type example in which every assignment of types to jurisdictions invites either a migration or a budget change, and verify the absence of equilibrium case by case under these rules, not under the definition above.

## Depends on

None.

## Proof depends on

None.

## Sources

- Bewley (1981), A critique of Tiebout theory of local public expenditures, Econometrica: [doi:10.2307/1911519](https://doi.org/10.2307/1911519)
