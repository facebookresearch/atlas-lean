# Subgame-perfect implementation

Subgame-perfect implementation asks for an extensive-form mechanism whose subgame-perfect equilibrium outcomes coincide, at every state, with what a social choice correspondence prescribes, so that sequential rationality, not simultaneous best responses alone, selects the planner's objective.

**Setting.** There are $n\ge 2$ agents $N=\{1,\dots,n\}$, a nonempty set $A$ of outcomes and a nonempty set $\Theta$ of states. At state $\theta$ agent $i$ has a complete and transitive preference $R_i(\theta)$ on $A$ with strict part $P_i(\theta)$. Information is complete: the state is common knowledge among the agents but unknown to the designer. A social choice correspondence $F$ assigns to each $\theta$ a nonempty set $F(\theta)\subseteq A$; it is a social choice function when every $F(\theta)$ is a singleton.

An extensive-form mechanism $\Gamma$ is a game form with finitely many stages: at each stage the agents choose actions simultaneously from possibly infinite action sets after observing all earlier actions, and each terminal history $h$ carries an outcome $g(h)\in A$. Together with a state $\theta$ it defines a game $\Gamma(\theta)$. Write $\mathrm{SPE}(\Gamma,\theta)$ for its set of pure-strategy subgame-perfect equilibria and $g(\mathrm{SPE}(\Gamma,\theta))$ for the set of outcomes they induce.

**Definition (Subgame-perfect implementation).** The mechanism $\Gamma$ implements $F$ in subgame-perfect equilibrium if

$$
g\bigl(\mathrm{SPE}(\Gamma,\theta)\bigr)=F(\theta)\qquad\text{for every }\theta\in\Theta .
$$

The correspondence $F$ is SPE-implementable if such a mechanism exists.

**Conventions.**

- Implementation is full: at every state a subgame-perfect equilibrium exists, every equilibrium outcome lies in $F(\theta)$, and every element of $F(\theta)$ is an equilibrium outcome.
- A mechanism with one simultaneous stage is a normal-form mechanism, whose subgame-perfect and Nash equilibria coincide; hence every Nash-implementable correspondence is SPE-implementable.
- The number of stages is finite, while action sets may be infinite.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Moore and Repullo, Subgame Perfect Implementation, Econometrica 56 (1988)](https://doi.org/10.2307/1911364)
