# Dixit no idle capacity in entry deterrence

When an incumbent can commit to capacity before a potential entrant decides whether to enter, capacity lowers its later marginal cost; if the entrant resolves indifference in the same way at every capacity, then in subgame-perfect equilibrium the incumbent never installs capacity it leaves idle, and it either deters entry or accommodates it.

**Setting.** Homogeneous good with twice differentiable inverse demand $P$, $P^{\prime}<0$ and $P^{\prime}(Q)+qP^{\prime\prime}(Q)<0$ for $0\le q\le Q$. Stage 1: the incumbent installs capacity $k\ge 0$ at unit cost $r>0$, which is sunk. Stage 2: the entrant decides whether to enter at fixed cost $F>0$, with the same tie-break at every capacity where entry would give it zero profit (for example, it always stays out then); after that active firms choose outputs in a Cournot game. The incumbent produces up to $k$ at unit cost $w\ge 0$ and beyond $k$ at $w+r$; the entrant produces at unit cost $w+r$. Stage-2 Cournot equilibria are unique.

**Theorem (Dixit 1980).** In any subgame-perfect equilibrium the incumbent does not install strictly idle capacity: $k^*\le q_1^*$. Production above installed capacity is allowed under the stated technology. Entry is deterred when the entrant's net continuation profit is negative (or zero if its tie-break is to stay out); otherwise the incumbent accommodates entry. The common tie-break is needed: an entrant that is indifferent at many capacities and stays out at only one of them can make the incumbent choose that one, even if part of it stays idle.

## Depends on

- [Free-entry oligopoly equilibrium](free-entry-oligopoly-equilibrium.md)
- [Cournot game with general demand](../oligopoly-and-product-differentiation/cournot-game-general-demand.md)

## Proof depends on

None.

## Expansion

- Given $k$, the incumbent stage-2 reaction function equals its reaction at cost $w$ when that output is below $k$, at cost $w+r$ when that output exceeds $k$, and $k$ in between.
- Credible post-entry outputs therefore lie between the Cournot outputs at costs $w+r$ and $w$.
- Any capacity above the incumbent's output raises cost without changing stage-2 play, so it is never optimal: a slightly smaller capacity still covers this output and, if entry is deterred, also the output after entry, which is no larger. So the entrant's profit from entering is the same, and by the common tie-break its decision is too.
- Compare the best deterring capacity with the best accommodating capacity to obtain the dichotomy.

## Sources

- Avinash Dixit, The role of investment in entry-deterrence, Economic Journal 90(357) (1980), 95-106: [doi:10.2307/2231658](https://doi.org/10.2307/2231658)
