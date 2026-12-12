# Milgrom–Roberts supermodular games equilibrium and lattice theorem

In a game with strategic complementarities, a player's incentive to raise a strategy increases when the other players raise theirs. Milgrom and Roberts (1990) showed that in such supermodular games the strategies surviving iterated elimination of strictly dominated strategies are bracketed by a largest and a smallest pure Nash equilibrium. Consequently rationalizable strategies and the limit points of adaptive learning lie in the same order interval, mixed and correlated equilibria assign probability one to it, and the game is dominance solvable exactly when the two extremal equilibria coincide.

## Statement

Let $G=(N,(S_i)_{i\in N},(u_i)_{i\in N})$ be a supermodular game, and give $S=\prod_i S_i$ the coordinatewise order. Call a pure strategy $s_i$ strictly dominated relative to a product set $T=\prod_j T_j\subseteq S$ if some $s_i'\in S_i$ satisfies $u_i(s_i',s_{-i})\gt u_i(s_i,s_{-i})$ for every $s_{-i}\in T_{-i}$. Let $T^0=S$, let $T^{k+1}$ consist of the profiles in $T^k$ none of whose coordinates is strictly dominated relative to $T^k$, and let $T^{\infty}=\bigcap_{k\ge 0}T^k$ be the set of serially undominated profiles.

1. **Extremal equilibria.** $T^{\infty}$ has a largest element $\bar s$ and a smallest element $\underline{s}$, and both $\bar s$ and $\underline{s}$ are pure Nash equilibria of $G$.
2. **Bracketing.** Every serially undominated profile $s\in T^{\infty}$, and in particular every pure Nash equilibrium and every profile of rationalizable strategies, satisfies $\underline{s}\le s\le\bar s$. Every mixed strategy Nash equilibrium and every correlated equilibrium assigns probability one to the order interval $[\underline{s},\bar s]=\lbrace s\in S : \underline{s}\le s\le\bar s\rbrace$.
3. **Dominance solvability.** The following are equivalent: $G$ has a unique pure Nash equilibrium; $\underline{s}=\bar s$; $T^{\infty}$ is a single profile.
4. **Learning.** For every sequence of strategy profiles $(s(t))_{t\ge 0}$ consistent with adaptive dynamic behavior, in the sense that for every $T$ there is $T'$ such that each $s_i(t)$ with $t\ge T'$ is not strictly dominated relative to the order interval spanned by $\lbrace s(\tau) : T\le\tau\lt t\rbrace$, the order limits satisfy $\underline{s}\le\liminf_t s(t)\le\limsup_t s(t)\le\bar s$.

## Depends on

- [Infinite and supermodular strategic games](infinite-and-supermodular-strategic-games.md)
- [Existence of mixed Nash equilibria in finite games](../../noncooperative-games/nash-s-theorem/exists-is-mixed-nash.md)

## Proof depends on

- [Infinite and supermodular strategic games](infinite-and-supermodular-strategic-games.md)

## Expansion

- Topkis's monotonicity theorem: under supermodularity in $s_i$ and increasing differences, the best-reply correspondence has largest and smallest selections that are increasing in $s_{-i}$; order upper semicontinuity makes them attained on the complete lattice $S_i$.
- Show by induction that the order interval $[\underline{s}^k,\bar s^k]$ spanned by $T^k$ satisfies $\bar s^{k+1}=\bar B(\bar s^k)$ and $\underline{s}^{k+1}=\underline{B}(\underline{s}^k)$ for the extremal best replies $\bar B$ and $\underline{B}$.
- Pass to the limit with order continuity in $s_{-i}$ to show the limits $\bar s$ and $\underline{s}$ are fixed points of $\bar B$ and $\underline{B}$, hence Nash equilibria; Tarski's lattice fixed point theorem gives an alternative route to existence.
- Relate rationalizability, correlated equilibrium supports and adaptive dynamics to the iterated deletion sets $T^k$.

## Sources

- Paul Milgrom and John Roberts, "Rationalizability, Learning, and Equilibrium in Games with Strategic Complementarities", *Econometrica* 58(6):1255–1277, 1990, [doi:10.2307/2938316](https://doi.org/10.2307/2938316).
