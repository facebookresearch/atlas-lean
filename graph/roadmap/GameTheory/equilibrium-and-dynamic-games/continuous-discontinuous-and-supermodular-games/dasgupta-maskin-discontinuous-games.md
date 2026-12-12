# Dasgupta–Maskin discontinuous games equilibrium existence theorem

Many economic games, such as price competition, auctions and location games, have payoffs that jump when two players' strategies coincide or stand in some fixed relation. Dasgupta and Maskin (1986) gave conditions under which such discontinuous games still have equilibria: a pure strategy theorem based on upper semicontinuity and graph continuity, and a mixed strategy theorem for games whose discontinuities lie on a lower-dimensional set.

## Statement

Let $G=(N,(S_i)_{i\in N},(u_i)_{i\in N})$ be a strategic game with finitely many players.

**Graph continuity.** The payoff $u_i$ is graph continuous if for every $\bar s\in S$ there is a function $F_i\colon S_{-i}\to S_i$ with $F_i(\bar s_{-i})=\bar s_i$ such that $s_{-i}\mapsto u_i(F_i(s_{-i}),s_{-i})$ is continuous at $\bar s_{-i}$.

1. **Pure strategies.** Suppose every $S_i$ is a nonempty compact convex subset of a Euclidean space, and every $u_i$ is upper semicontinuous on $S$, quasiconcave in $s_i$, and graph continuous. Then $G$ has a pure Nash equilibrium.
2. **Mixed strategies.** Suppose every $S_i=[a_i,b_i]\subseteq\mathbb{R}$ is a closed bounded interval of positive length ($a_i\lt b_i$) and every $u_i$ is bounded. For each player $i$ let finitely many one-to-one continuous functions $f^d_{ij}\colon\mathbb{R}\to\mathbb{R}$, for $j\ne i$ and $d=1,\dots,D(i)$, be given, and suppose $u_i$ is continuous at every point outside the set

    $$
    S^{\ast}(i)=\lbrace s\in S : s_j=f^d_{ij}(s_i)\text{ for some } j\ne i \text{ and some } d\rbrace .
    $$

    Suppose further that $\sum_{i\in N}u_i$ is upper semicontinuous on $S$, and that each $u_i$ is weakly lower semicontinuous in $s_i$: for every $\bar s_i\in S_i$ there is $\lambda\in[0,1]$ such that for every $s_{-i}\in S_{-i}$

    $$
    \lambda\liminf_{s_i\uparrow\bar s_i}u_i(s_i,s_{-i})+(1-\lambda)\liminf_{s_i\downarrow\bar s_i}u_i(s_i,s_{-i})\ge u_i(\bar s_i,s_{-i}),
    $$

    where at an endpoint of $S_i$ only the one-sided limit that exists is used, with $\lambda$ equal to $1$ or $0$ accordingly. Then $G$ has a Nash equilibrium in mixed strategies.

    Dasgupta and Maskin require weak lower semicontinuity only on the discontinuity slice: for $\bar s_i$ in the projection onto $S_i$ of the set $S^{\ast\ast}(i)\subseteq S^{\ast}(i)$ of points at which $u_i$ is discontinuous, and only for those $s_{-i}$ with $(\bar s_i,s_{-i})\in S^{\ast\ast}(i)$. The global condition stated here implies theirs, and the conclusion holds under their weaker hypothesis.

## Depends on

- [Infinite and supermodular strategic games](infinite-and-supermodular-strategic-games.md)
- [Debreu–Glicksberg–Fan continuous game equilibrium existence theorem](debreu-glicksberg-fan-existence.md)

## Proof depends on

- [Debreu–Glicksberg–Fan continuous game equilibrium existence theorem](debreu-glicksberg-fan-existence.md)
- [Existence of mixed Nash equilibria in finite games](../../noncooperative-games/nash-s-theorem/exists-is-mixed-nash.md)
- [Kakutani fixed point theorem](../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md)

## Expansion

- Pure strategies: smooth or restrict the best-reply problem so that a fixed point theorem applies, then use upper semicontinuity and graph continuity to show that limits of approximate equilibria are equilibria.
- Mixed strategies: approximate $G$ by finite games on finer and finer grids of the intervals, take mixed equilibria of the finite games, and extract a weak-$\ast$ convergent subsequence of the equilibrium strategies.
- Show the limit has no atoms on the discontinuity sets that could be profitably undercut, using the upper semicontinuity of $\sum_i u_i$; weak lower semicontinuity then rules out profitable deviations by the limit strategies.

## Sources

- Partha Dasgupta and Eric Maskin, "The Existence of Equilibrium in Discontinuous Economic Games, I: Theory", *The Review of Economic Studies* 53(1):1–26, 1986, [doi:10.2307/2297588](https://doi.org/10.2307/2297588).
