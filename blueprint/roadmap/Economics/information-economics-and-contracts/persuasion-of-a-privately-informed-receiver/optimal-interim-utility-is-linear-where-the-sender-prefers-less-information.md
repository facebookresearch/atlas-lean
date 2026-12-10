# Optimal interim utilities are piecewise linear between the sign changes of the virtual weight

In [persuasion of a privately informed receiver](persuasion-mechanisms-for-a-privately-informed-receiver.md), suppose $\rho$ is continuous and $G$ has a continuously differentiable density $g$, let $I = g' + \rho g$ as in [the sender's payoff in terms of the receiver's interim utility](senders-payoff-in-terms-of-the-receivers-interim-utility.md), and suppose $I$ is nonzero almost everywhere and changes sign exactly at $0 < r_1 < \dots < r_n < 1$; put $r_0 = 0$ and $r_{n+1} = 1$. Let $\mathcal U$ be the set of convex $U : [0, 1] \to \mathbb{R}$ with $\underline U \le U \le \bar U$. For every $U \in \mathcal U$ there is $U^* \in \mathcal U$ with $U^*(r_i) = U(r_i)$ for $i = 0, \dots, n + 1$ and $\int_0^1 U^* I \ge \int_0^1 U I$ such that, for each $i \in \{0, \dots, n\}$:

1. if $I > 0$ on $(r_i, r_{i+1})$, then on $[r_i, r_{i+1}]$ the function $U^*$ is the greatest convex function with the values $U(r_i)$ and $U(r_{i+1})$ at the end points that does not exceed $\bar U$;
2. if $I < 0$ on $(r_i, r_{i+1})$, then on $[r_i, r_{i+1}]$ the function $U^*$ is the larger of the two lines $r \mapsto U(r_i) + U'(r_i^+)(r - r_i)$ and $r \mapsto U(r_{i+1}) + U'(r_{i+1}^-)(r - r_{i+1})$, where $U'(r_i^+)$ and $U'(r_{i+1}^-)$ are the one-sided derivatives of $U$.

In particular, the supremum of the Sender's expected utility over incentive-compatible mechanisms is attained, if at all, among mechanisms whose interim utility has this form on every interval between consecutive sign changes.

## Proof sketch

Define $U^*$ interval by interval. On an interval where $I > 0$, the convex functions on $[r_i, r_{i+1}]$ with the given end values that do not exceed $\bar U$ include $U$, and their pointwise supremum is again such a function, so $U^* \ge U$ there. On an interval where $I < 0$, the two lines are supporting lines of the convex function $U$, so $U^* \le U$ there; and $U^* \ge \underline U$, because the line through $r_i$ has slope at least $-1$ and starts at $U(r_i) \ge \mathbb{E}[\omega] - r_i$, while the line through $r_{i+1}$ has slope at most $0$ and ends at $U(r_{i+1}) \ge 0$. The one-sided slopes of $U^*$ at each $r_i$ move only in directions that keep the left slope at most the right slope, so $U^*$ is convex on $[0, 1]$, and $\underline U \le U^* \le \bar U$ holds on every interval. Finally $U^* - U$ has the sign of $I$ on each interval, so $\int (U^* - U) I \ge 0$. By [the characterization of implementable interim utilities](implementable-interim-utilities-are-convex-and-bounded.md) and the sender's payoff formula, the Sender's problem is to maximize $\int U I$ over the implementable $U$.

## Depends on

- [The sender's payoff in terms of the receiver's interim utility](senders-payoff-in-terms-of-the-receivers-interim-utility.md)

## Proof depends on

- [The sender's payoff in terms of the receiver's interim utility](senders-payoff-in-terms-of-the-receivers-interim-utility.md)
- [Implementable interim utilities are the convex functions between the no-disclosure and full-disclosure bounds](implementable-interim-utilities-are-convex-and-bounded.md)

## Sources

- A. Kolotilin, T. Mylovanov, A. Zapechelnyuk and M. Li, "Persuasion of a privately informed receiver", *Econometrica* 85(6) (2017), 1949–1964, <https://doi.org/10.3982/ECTA13251>: Section 4.2, properties (P1) and (P2) and Theorem 2. The source concludes that the problem (11) is an optimization over the values $(U(r_1), \dots, U(r_n))$; this page states the improvement step, with the one-sided derivatives of the given function in (P2), from which that conclusion is drawn, and uses the set of convex functions between the bounds as the source's problem (11) does. Read in the published version.
