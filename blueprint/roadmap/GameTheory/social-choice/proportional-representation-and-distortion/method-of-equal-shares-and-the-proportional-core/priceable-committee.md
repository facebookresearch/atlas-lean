# Priceable committee in an approval election

An approval election consists of a finite set $N$ of voters, a finite set $C$ of candidates and approval ballots $A_i \subseteq C$ for $i \in N$; $N_c$ is the set of voters approving $c$. Every candidate costs one unit. Priceability is defined for every set $W \subseteq C$, of any size, so it also applies to outputs with fewer than $k$ members such as those of the Method of Equal Shares. A set $W \subseteq C$ is **priceable** if there are a common voter budget $B > 0$ and payments $p_i(c) \ge 0$ ($i \in N$, $c \in C$) such that

1. $p_i(c) = 0$ whenever $c \notin A_i$, and $p_i(c) = 0$ whenever $c \notin W$;
2. $\sum_{c \in C} p_i(c) \le B$ for every voter $i$;
3. $\sum_{i \in N} p_i(c) = 1$ for every $c \in W$;
4. for every $c \notin W$,

    $$
    \sum_{i \in N_c} \Bigl(B - \sum_{d \in C} p_i(d)\Bigr) \le 1 .
    $$

## Remarks

**The source's claims beyond the statement above.** Peters and Skowron define a price system with voter budget $1$ and a common candidate price $p > 0$: payments $\pi_i : C \to [0, \infty)$ with $\sum_c \pi_i(c) \le 1$, $\pi_i(c) = 0$ for $c \notin A_i$, $\sum_i \pi_i(c) = p$ for $c \in W$, $\sum_i \pi_i(c) = 0$ for $c \notin W$, and $\sum_{i \in N_c} (1 - \sum_{c'} \pi_i(c')) \le p$ for every $c \notin W$. In the proof of their Proposition 2 they allow budgets and prices to be rescaled.

## Depends on

- [Approval-based committee elections](../../computational-social-choice/approval-based-committee-elections.md)

## Sources

- D. Peters, P. Skowron, "Proportionality and the Limits of Welfarism", EC 2020, arXiv:1911.11747.
