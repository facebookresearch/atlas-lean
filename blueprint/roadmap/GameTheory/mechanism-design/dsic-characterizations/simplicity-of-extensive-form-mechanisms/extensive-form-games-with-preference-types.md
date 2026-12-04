# Extensive-form games with preference types

There is a finite set $N$ of agents and a finite set $X$ of outcomes. Each agent $i$ has a *type*, a weak preference ranking $\succsim_i$ over $X$ (indifferences allowed) from a domain $\mathcal P_i$.

A game $\Gamma$ is a finite imperfect-information extensive-form game with perfect recall: a finite set $H$ of partially ordered histories, each terminal history carrying an outcome in $X$, and at each non-terminal history $h$ one agent $i_h$ chooses an action from a finite set $A(h)$ with $|A(h)| > 1$, no agent moving twice in a row; Nature may also move, choosing actions with known probabilities. The histories $H_i$ at which $i$ moves are partitioned into information sets $\mathcal I_i$. An information set $I_1$ *precedes* $I_2$, written $I_1 \le I_2$, if some $h_1 \in I_1$ is a subhistory of some $h_2 \in I_2$, and an outcome is *possible at* $I$ if it obtains at some terminal history extending a history in $I$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Marek Pycia and Peter Troyan, "A Theory of Simplicity in Games and Mechanism Design", Econometrica 91(4) (2023), 1495–1526, doi:10.3982/ECTA16310, Sections 2.1–2.2 (pp. 1500–1501).
