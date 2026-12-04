# Sequential veto bargaining games

A Proposer and a Vetoer bargain over an action $a \in \mathbb{R}$. In each period $t = 0, 1, 2, \dots$, until agreement, Proposer makes a proposal $a_t$ that Vetoer accepts or rejects; the game ends at acceptance. Both discount with a common $\delta \in [0, 1)$: agreement on $a_T$ in period $T$ gives Proposer $\delta^T u(a_T)$ and Vetoer $\delta^T u_V(a_T, v)$, and both get $0$ if agreement never occurs, so the status quo action $0$ has utility $0$ for both. Vetoer's type $v \in \mathbb{R}$ is her private information, drawn from a distribution $F$. Proposer's utility $u$ is strictly increasing on $(-\infty, 1]$ and strictly decreasing on $[1, \infty)$, and $u_V(\cdot, v)$ is strictly single-peaked at $v$.

A strategy of Proposer assigns to every history of rejected proposals a probability distribution over proposals; a strategy of Vetoer assigns to every history and type a probability of accepting the last proposal. An *equilibrium* is a perfect Bayesian equilibrium: both players are sequentially rational, Proposer's belief is updated by Bayes' rule after any rejection that has positive probability, proposals do not by themselves change his belief, and beliefs stay supported in the support of the prior.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Nageeb Ali, Navin Kartik and Andreas Kleiner, "Sequential Veto Bargaining With Incomplete Information", Econometrica 91(4) (2023), 1527–1562, doi:10.3982/ECTA20658, Section 2 (p. 1530) and footnote 20 (p. 1541).
