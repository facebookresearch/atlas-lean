# Reny's better-reply security equilibrium existence theorem

Reny (1999) found a single condition on a discontinuous game, better-reply security, that together with compactness and quasiconcavity guarantees a pure strategy Nash equilibrium, and that applied to the mixed extension guarantees a mixed strategy equilibrium. Better-reply security asks that at every non-equilibrium profile which is a limit of profiles with converging payoffs, some player has a deviation that secures a strictly higher payoff against all nearby strategies of the others.

## Definitions

Let $G=(N,(S_i)_{i\in N},(u_i)_{i\in N})$ be a compact game, and write $u=(u_1,\dots,u_n)\colon S\to\mathbb{R}^n$ for the vector payoff function. Let $\overline{\Gamma}$ be the closure in $S\times\mathbb{R}^n$ of the graph $\lbrace (s,u(s)) : s\in S\rbrace$.

- Player $i$ can secure a payoff $\alpha\in\mathbb{R}$ at $s\in S$ if there is $\bar s_i\in S_i$ and an open neighborhood $V$ of $s_{-i}$ in $S_{-i}$ such that $u_i(\bar s_i,s'_{-i})\ge\alpha$ for every $s'_{-i}\in V$.
- $G$ is better-reply secure if, whenever $(s^{\ast},u^{\ast})\in\overline{\Gamma}$ and $s^{\ast}$ is not a Nash equilibrium, some player $i$ can secure a payoff strictly greater than $u^{\ast}_i$ at $s^{\ast}$.
- $G$ is payoff secure if for every $s\in S$, every $\varepsilon\gt 0$ and every player $i$, player $i$ can secure $u_i(s)-\varepsilon$ at $s$.
- $G$ is reciprocally upper semicontinuous if, whenever $(s,v)\in\overline{\Gamma}$ and $u(s)\le v$ coordinatewise, then $u(s)=v$.

## Statement

1. **Pure strategies.** If every $S_i$ is a nonempty compact convex subset of a Hausdorff topological vector space, every $u_i$ is bounded and quasiconcave in $s_i$, and $G$ is better-reply secure, then $G$ has a pure Nash equilibrium.
2. **A sufficient condition.** If $G$ is payoff secure and reciprocally upper semicontinuous, then $G$ is better-reply secure.
3. **Mixed strategies.** If every $S_i$ is a nonempty compact Hausdorff space, every $u_i$ is bounded and Borel measurable, and the mixed extension of $G$ is better-reply secure, then $G$ has a Nash equilibrium in mixed strategies.

## Depends on

- [Infinite and supermodular strategic games](infinite-and-supermodular-strategic-games.md)
- [Debreu–Glicksberg–Fan continuous game equilibrium existence theorem](debreu-glicksberg-fan-existence.md)

## Proof depends on

- [Kakutani fixed point theorem](../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md)
- [Infinite and supermodular strategic games](infinite-and-supermodular-strategic-games.md)

## Expansion

- Assume no equilibrium exists; for each profile use better-reply security and compactness of $\overline{\Gamma}$ to find a player, a securing deviation and an open neighborhood, and extract a finite subcover of $S$.
- On the finite-dimensional convex hull of the finitely many securing deviations, build a continuous approximate best-reply map with a partition of unity, apply a fixed point theorem, and use quasiconcavity to contradict the choice of the cover.
- Sufficient condition: at a non-equilibrium limit point, reciprocal upper semicontinuity lets a profitable deviation at $s^{\ast}$ beat $u^{\ast}_i$, and payoff security turns it into a secured payoff.
- Mixed strategies: the mixed extension of a compact game is again compact, convex and quasiconcave (indeed affine) in each player's own strategy, so the pure statement applies to it.

## Sources

- Philip J. Reny, "On the Existence of Pure and Mixed Strategy Nash Equilibria in Discontinuous Games", *Econometrica* 67(5):1029–1056, 1999, [doi:10.1111/1468-0262.00069](https://doi.org/10.1111/1468-0262.00069).
