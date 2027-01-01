# Maskin-Tirole Edgeworth cycles and kinked demand

Maskin and Tirole show that patient duopolists who alternate in setting prices for a homogeneous good can sustain either a stable focal price, the kinked-demand pattern, or perpetual Edgeworth cycles of undercutting followed by price jumps.

**Setting.** Two firms with zero cost sell a homogeneous good with demand $D(p)=1-p$, so market profit is $\pi(p)=p(1-p)$, maximized over all prices at $p^m=\frac12$ (for odd $k$ this unrestricted optimum is not on the grid below). Prices lie on the grid $\{0,\frac1k,\frac2k,\dots,1\}$ for an integer $k\ge 2$. Time is discrete; firm 1 moves in odd periods and firm 2 in even periods, and a price stays fixed for two periods. In each period the lower-priced firm serves the market, ties being split equally. Firms discount by $\delta\in(0,1)$. A *Markov perfect equilibrium* is a subgame-perfect equilibrium in which each firm's price, possibly random, depends only on the rival's current price.

**Definition (equilibrium types).** A Markov perfect equilibrium is of *kinked-demand* type if, from any initial price, play reaches a focal price $p^f$ that both firms then keep forever. It is of *Edgeworth-cycle* type if no price is absorbing and along the path prices fall by undercutting until one firm jumps back up to a high price.

**Theorem (Maskin and Tirole 1988).** There are $\bar k$ and, for each $k\ge\bar k$, a $\bar\delta_k<1$ such that for all $\delta\in(\bar\delta_k,1)$ the game has both a Markov perfect equilibrium of kinked-demand type and one of Edgeworth-cycle type.

## Expansion

- Write each firm's dynamic-programming problem given the rival's Markov reaction function, with values evaluated on the finite price grid.
- Construct kinked-demand equilibria: reactions do not follow increases above a high focal price $p^f$, and a price cut is punished by low prices from which play returns to $p^f$, so the focal price is stable for patient firms. Specify the reaction at every price of the grid, and check the return to $p^f$ from every off-path price as well as the incentives at $p^f$. Reactions that merely match every price cut do not work: each lower price would then be absorbing, and play would not return to $p^f$.
- Construct cycle equilibria: undercut by one grid step while prices are high, and when prices reach a low level a firm jumps up, with the war-of-attrition indifference at the bottom resolved by randomization when needed.
- Verify both constructions satisfy the one-shot deviation principle for $\delta$ near $1$ on a fine grid.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Maskin and Tirole (1988), A Theory of Dynamic Oligopoly, II: Price Competition, Kinked Demand Curves, and Edgeworth Cycles, Econometrica 56(3), 571–599](https://www.jstor.org/stable/1911701)
