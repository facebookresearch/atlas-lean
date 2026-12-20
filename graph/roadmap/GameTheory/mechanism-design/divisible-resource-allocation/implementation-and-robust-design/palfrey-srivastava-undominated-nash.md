# Undominated Nash implementation

Palfrey and Srivastava showed that removing weakly dominated messages from Nash equilibrium makes implementation almost unrestricted: with three or more agents and states distinguished by preference reversals, every social choice correspondence satisfying no veto power is implementable in undominated Nash equilibrium.

**Setting.** There are $n\ge 3$ agents, a finite outcome set $A$ and states $\Theta$ with complete and transitive preferences $R_i(\theta)$ on $A$; information is complete among agents. Assume value-distinguished states: for all $\theta\ne\phi$ there are an agent $i$ and outcomes $a,b$ with

$$
a\,P_i(\theta)\,b\qquad\text{and}\qquad b\,P_i(\phi)\,a .
$$

A social choice correspondence $F$ satisfies no veto power if, whenever an outcome $a$ is weakly preferred to all of $A$ by at least $n-1$ agents at $\theta$, $a\in F(\theta)$. In a mechanism $(M,g)$, a message $m_i$ is weakly dominated at $\theta$ if some $m_i'$ gives agent $i$ a weakly preferred outcome against every $m_{-i}$ and a strictly preferred one against some $m_{-i}$. An undominated Nash equilibrium at $\theta$ is a Nash equilibrium of the game at $\theta$ in which no agent's message is weakly dominated at $\theta$.

**Theorem (Palfrey and Srivastava 1991).** Under these assumptions every social choice correspondence satisfying no veto power is implementable in undominated Nash equilibrium: there is a mechanism whose set of undominated Nash equilibrium outcomes equals $F(\theta)$ at every state $\theta$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Each agent announces a state, an outcome and auxiliary components; preference reversals between distinct states let the mechanism make reporting one's own preferences truthfully weakly dominant against deviations, via test outcomes $a,b$ attached to each report.
- Unanimous truthful announcements yield an element of $F$, while disagreement triggers a tail-chasing game in which no message is undominated unless all but one agent receive a top outcome, which no veto power places in $F$.
- Verifying that every element of $F(\theta)$ is supported by an undominated equilibrium completes full implementation.

## Sources

- [Palfrey and Srivastava, Nash Implementation Using Undominated Strategies, Econometrica 59 (1991)](https://doi.org/10.2307/2938266)
