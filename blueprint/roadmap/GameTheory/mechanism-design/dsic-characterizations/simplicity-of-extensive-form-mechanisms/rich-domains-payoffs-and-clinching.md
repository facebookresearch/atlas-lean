# Rich domains, payoffs and clinching

In the setting of [extensive-form games with preference types](extensive-form-games-with-preference-types.md), each agent has a reflexive and transitive *structural dominance* relation $\trianglerighteq_i$ on $X$, and every type in $\mathcal P_i$ is consistent with it: $x \trianglerighteq_i y$ implies $x \succsim_i y$, and strict dominance implies strict preference. A *payoff* of $i$ is a class of mutually $\trianglerighteq_i$-dominating outcomes, and the domain is *rich* if the induced preferences over payoffs are exactly all strict rankings of payoffs. An environment is *without transfers* if every $\trianglerighteq_i$ is symmetric.

In a perfect-information game, $P_i(h)$ is the set of payoffs possible for $i$ at $h$; $i$ has *clinched* $x$ at $h$ if every terminal history extending $h$ gives $i$ payoff $x$; an action of $i$ at $h$ is *clinching* if $i$ has clinched some payoff after it, and *passing* otherwise; $C_i(h)$ is the set of payoffs clinchable at $h$ (by convention $C_i(\bar h) = \{x\}$ at a terminal history $\bar h$ at which $i$ obtains payoff $x$), and $C_i^{\subset}(h)$ the payoffs clinchable by $i$ at some strict subhistory of $h$. A payoff $x$ *becomes impossible* for $i$ at $h$ (where $i$ moves at $h$ or $h$ is terminal, and $i$ moved before) if $x \in P_i(h')$ at every strict subhistory $h'$ where $i$ moves but $x \notin P_i(h)$, and it is *previously unclinchable* if $x \notin C_i^{\subset}(h)$. A strategy is *greedy* if at each of $i$'s histories it clinches the best possible payoff in $P_i(h)$ when that payoff is clinchable, and passes otherwise.

## Depends on

- [Extensive-form games with preference types](extensive-form-games-with-preference-types.md)

## Proof depends on

None.

## Sources

- Marek Pycia and Peter Troyan, "A Theory of Simplicity in Games and Mechanism Design", Econometrica 91(4) (2023), 1495–1526, doi:10.3982/ECTA16310, Section 4 and Section 4.1 (pp. 1507–1510).
