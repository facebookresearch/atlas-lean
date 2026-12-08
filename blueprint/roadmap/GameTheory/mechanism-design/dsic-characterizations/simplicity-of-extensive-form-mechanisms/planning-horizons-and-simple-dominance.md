# Planning horizons and simple dominance

In a game of the kind described in [extensive-form games with preference types](extensive-form-games-with-preference-types.md), each information set $I^* \in \mathcal I_i$ has a *planning horizon* $\mathcal I_{iI^*} \subseteq \{I \in \mathcal I_i : I \ge I^*\}$ containing $I^*$. A *strategic plan* $S_{iI^*}(\succsim_i)$ assigns an action in $A(I)$ to each $I \in \mathcal I_{iI^*}$, and a *strategic collection* is a family of strategic plans over all $I^* \in \mathcal I_i$ and types. A *mechanism* is a game together with a strategic collection for each agent; its *induced strategy* plays $S_{iI}(\succsim_i)(I)$ at each $I$, and two mechanisms are *equivalent* if their induced strategies give the same distribution over outcomes for every type profile.

A strategic plan is *simply dominant* at $I^*$ for type $\succsim_i$ if the worst possible outcome in the continuation game when $i$ follows the plan at every $I \in \mathcal I_{iI^*}$ is weakly preferred to the best possible outcome after any other action at $I^*$. A strategic collection is simply dominant if, for every type, the plan at every information set on the path of its induced strategy is simply dominant.

For $k \in \{0, 1, 2, \dots, \infty\}$, agent $i$ has *$k$-step foresight* if $\mathcal I_{iI^*}$ consists of the $I \ge I^*$ in $\mathcal I_i$ such that every chain $I^* < I_1 < \dots < I_k < I$ has some $I_l \notin \mathcal I_i$. The resulting simply dominant collections are *$k$-step dominant* (*obviously dominant* for $k = \infty$, *one-step dominant* for $k = 1$ and *strongly obviously dominant* for $k = 0$), and a strategy is *(strongly) obviously dominant* if a (strongly) obviously dominant collection induces it; a mechanism admitting them is *obviously strategy-proof* (OSP) for $k = \infty$, *one-step simple* (OSS) for $k = 1$ and *strongly obviously strategy-proof* (SOSP) for $k = 0$.

## Depends on

- [Extensive-form games with preference types](extensive-form-games-with-preference-types.md)

## Proof depends on

None.

## Sources

- Marek Pycia and Peter Troyan, "A Theory of Simplicity in Games and Mechanism Design", Econometrica 91(4) (2023), 1495–1526, doi:10.3982/ECTA16310, Sections 3.1–3.2 (pp. 1501–1503).
