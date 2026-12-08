# Credible protocols

The environment has a finite set $N$ of agents, outcomes $X$, a type space $\Theta_N = \prod_{i \in N} \Theta_i$ with a $\sigma$-algebra and a probability measure $D$, utilities $u_i : X \times \Theta_i \to \mathbb{R}$, and for each agent a partition $\Omega_i$ of $X$ describing what $i$ directly observes about the outcome. A *mechanism* $G$ is an extensive game form with imperfect information, perfect recall and finite depth, whose terminal histories $z$ carry outcomes $g(z) \in X$; an ex ante strategy $S_i$ maps types to interim strategies (choices of an available action at each information set of $i$). A *protocol* is a pair $(G, S_N)$; it is *Bayes incentive-compatible* (BIC) if each $S_i(\theta_i)$ maximizes

$$
\mathbb{E}_{\theta_{-i}}[u_i(x^G(\sigma_i, S_{-i}(\theta_{-i})),\theta_i)]
$$

over interim strategies $\sigma_i$.

The auctioneer, player $0$ with utility $u_0 : X \times \Theta_N \to \mathbb{R}$, runs the *messaging game*: repeatedly she either chooses an outcome $x \in X$ and ends the game, or privately sends some agent $i$ one of $i$'s information sets $I_i$ of $G$ and privately receives an action available there. The rule-following strategy $S^G_0$ traverses $G$ and ends with $g(z)$. Agent $i$'s *observation* is his own sequence of messages and replies together with the cell of $\Omega_i$ containing the outcome. An auctioneer strategy $\hat S_0$ is *safe* if for every agent $i$ and every type profile $\theta_N$ there is $\hat\theta_{-i}$ such that $i$'s observation under $(\hat S_0, S_N, \theta_N)$ equals his observation under $(S^G_0, S_N, (\theta_i, \hat\theta_{-i}))$. The protocol is *credible* if $S^G_0$ maximizes $\mathbb{E}_{\theta_N}[u_0(S_0, S_N, \theta_N)]$ over all safe $S_0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 2 (environment, Table I, Definition 1, the messaging game, Definitions 3–4).
