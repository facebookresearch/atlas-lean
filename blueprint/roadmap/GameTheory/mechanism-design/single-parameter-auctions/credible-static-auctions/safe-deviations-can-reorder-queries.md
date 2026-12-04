# Safe deviations can reorder queries

In the [credible-protocol framework](credible-protocols.md), take three agents, each with one information set, two actions $l_i, r_i$ and two types that play them, and outcomes $a, b, c$. Agent 1 observes only whether the outcome lies in $\{a, b\}$ or is $c$; agents 2 and 3 observe the outcome. The mechanism: agent 1 moves first; after $l_1$, agent 3 moves, with outcome $a$ after $l_3$ and $c$ after $r_3$; after $r_1$, agent 2 moves and then agent 3, in the same information set as before, with outcomes $b$ after $(l_2, l_3)$, $c$ after $(l_2, r_3)$, $c$ after $(r_2, l_3)$ and $b$ after $(r_2, r_3)$.

Consider the auctioneer strategy that follows the rules after $l_1$ and, after $r_1$, queries agent 3 first, choosing $a$ if agent 3 plays $l_3$ and otherwise querying agent 2, choosing $c$ after $l_2$ and $b$ after $r_2$. This strategy is safe, and at the type profile $(r_1, l_2, l_3)$ it yields $a$ where the rules yield $b$. So if the auctioneer prefers $a$ to every other outcome and that profile has positive probability, the mechanism is not credible. No safe deviation that queries the agents as the rules do at $(r_1, l_2, l_3)$ and changes only the final outcome can yield $a$ there.

## Proof sketch

Safety is checked profile by profile. Agent 1 is queried once in both strategies; after $l_1$ nothing changes, and after $r_1$ the deviation's outcomes $a$, $b$, $c$ fall in cells that the rules also produce after $r_1$ ($b$ at $(l_2, l_3)$, $b$ at $(r_2, r_3)$, $c$ at $(l_2, r_3)$). Agent 3 is queried once in both; after $l_3$ the deviation always gives $a$, which the rules give at $(l_1, \cdot, l_3)$, and after $r_3$ it gives $c$ or $b$, which the rules give at $(l_1, \cdot, r_3)$ and $(r_1, r_2, r_3)$. Agent 2 is not queried when $l_1$ is played or when $r_1$ is followed by $l_3$, and then sees $a$ or $c$, which the rules give at $(l_1, \cdot, l_3)$ and $(l_1, \cdot, r_3)$; when queried, after $r_1$ and $r_3$, he sees $c$ after $l_2$ and $b$ after $r_2$, as the rules give at $(r_1, l_2, r_3)$ and $(r_1, r_2, r_3)$. At $(r_1, l_2, l_3)$ the rules give $b$ and the deviation $a$. Under the rules, whenever agent 2 is queried the outcome is $b$ or $c$, so any strategy that queries agent 2 at $(r_1, l_2, l_3)$ and then chooses $a$ gives him an observation with no innocent explanation; getting $a$ there requires not querying him, that is, changing the order of queries before the end.

## Depends on

- [Credible protocols](credible-protocols.md)

## Proof depends on

None.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 2.3, Example 1 and Figure 2 (p. 434), the figure read from the published-article PDF (journal p. 434).
