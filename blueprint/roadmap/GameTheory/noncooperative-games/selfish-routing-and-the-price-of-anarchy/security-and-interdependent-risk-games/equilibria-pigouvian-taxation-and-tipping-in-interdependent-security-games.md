# Equilibria, Pigouvian taxation and tipping in interdependent security games

An agent invests in a best response iff $c_i \le p_i L_i \cdot \Pr[\text{no contagion reaches } i]$, so the incentive to invest does not increase as fewer peers invest. Starting from the all-invest profile and switching to non-investment, at each round, exactly the investing agents for which investing is not a best response, the process stops at a pure Nash equilibrium; so pure equilibria always exist. In symmetric games with $n \ge 1$ agents, cost $c$, direct-loss probability $p$ and loss $L$, where $\pi_k$ is the probability that no contagion reaches an agent when exactly $k$ others do not invest, both all-invest and none-invest are equilibria when $p L\, \pi_{n-1} < c < p L$; as the number of agents grows, with fixed $c > 0$ and positive transmission probability, investing eventually ceases to be a dominant strategy; and a tax $\tau > c - p L\, \pi_{n-1}$ on non-investment makes all-invest the only Nash equilibrium. If a coalition $K$ is such that, at the profile where exactly the agents of $K$ invest, investing is a best response for every agent outside $K$ (a tipping coalition), then, with $K$ held at investing and each other agent investing whenever investing is a best response, the best responses of the other agents lead to all-invest.

## Remarks

Heal and Kunreuther prove the existence of a pure equilibrium constructively, starting from the all-invest profile and switching to N the firms for which S is not a best response (Theorem 2 and its proof). Their critical coalition, for the equilibrium where none invest, is the tipping coalition above, with investing a best response outside it at the profile where exactly its members invest (Definition 4); it is one whose members' switch from N to S "will induce all non-members to follow suit" (Section 3).

Kunreuther and Heal (2003) exclude the cases where an agent is indifferent between investing and not investing (Section 2, note 5), and state the symmetric clause with strict inequalities, for the equilibria of $n$ identical agents (Section 2, "Multiple agents").

## Proof sketch

The investment gain is the direct risk discounted by the probability that contagion strikes anyway, which is monotone in the set of unprotected peers; this strategic complementarity gives monotone best-response dynamics, and the geometric sums for symmetric agents give the large-population limit.

## Expansion

Derived here, not stated in the source: each round of the process above switches at least one agent, so it stops within $n$ rounds, where $n$ is the number of agents. Iterating simultaneous best responses from the all-unprotected profile need not converge when an indifferent agent may choose either strategy: with two agents, agent 1 with $q_{21} = 0$ and $c_1 = p_1 L_1$, indifferent at every profile, investing exactly when agent 2 does not, and agent 2 with $p_2 L_2 = 20$, $q_{12} = \tfrac12$ and $c_2 = 15$, whose best response is to invest exactly when agent 1 does, the profiles cycle through $(N, N) \to (S, N) \to (S, S) \to (N, S) \to (N, N)$. The simultaneous best responses that invest whenever investing is a best response, ties included, iterated from the all-unprotected profile, are constant from round $n$ on, at a pure Nash equilibrium. Without its tie rule the tipping clause fails too: with two agents and $K = \{1\}$, if $q_{12} = 0$ and $c_2 = p_2 L_2$, agent 2 is indifferent at every profile, so $K$ is a tipping coalition, yet agent 2 may keep not investing.

Also derived here: with ties included, in symmetric games both all-invest and none-invest are equilibria if and only if $p L\, \pi_{n-1} \le c \le p L$; a tax $\tau$ on non-investment with $\tau > c_i$ for every agent $i$ makes investing strictly dominant for every agent, so all-invest is the only Nash equilibrium; and once a tipping coalition $K$ has led to all-invest, all-invest is a Nash equilibrium if and only if $c_i \le p_i L_i$ for every $i \in K$.

## Depends on

- [Interdependent security game](interdependent-security-game.md)

## Sources

- Howard Kunreuther and Geoffrey Heal, "Interdependent Security", Journal of Risk and Uncertainty 26 (2003), 231–249; locators from the authors' final version, https://www.cs.miami.edu/~burt/learning/Csc597.052/docs/02-06-HK.pdf, the version read: Section 2 ("The 2-Agent Problem" and its note 5, and "Multiple agents") for the symmetric game, Section 3 ("Fines and Subsidies") for the tax, and Section 4 ("Computer Security") for the large-population clause; and from its working paper, "Interdependent Security: The Case of Identical Agents", NBER Working Paper 8871 (2002), also read: Section 3 ("Taxation") and Section 4 ("Computer Security"), Proposition 3.
- Geoffrey Heal and Howard Kunreuther, "Modeling Interdependent Risks", Risk Analysis 27 (2007), 621–634, https://doi.org/10.1111/j.1539-6924.2007.00904.x; locators from its working paper, "Interdependent Security: A General Model", NBER Working Paper 10706 (2004), https://www.nber.org/papers/w10706, the version read: Section 3, equation (3), Theorem 2 and its proof, and Section 3.1, Definition 4.
