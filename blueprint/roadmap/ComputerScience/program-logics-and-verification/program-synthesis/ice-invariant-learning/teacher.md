# ICE feedback for an incorrect invariant

Fix an ICE target $(P,N,R)$ and a hypothesis $H$. A legal rejecting reply is **one tagged observation**. Its payload specifies both what failed and how the accumulated sample $S=(E,C,I)$ changes:

- **Positive $x$:** $x\in P$ and $x\notin H$. Replace $E$ by $E\cup\{x\}$.
- **Negative $x$:** $x\in N$ and $x\in H$. Replace $C$ by $C\cup\{x\}$.
- **Implication $(x,y)$:** $(x,y)\in R$, $x\in H$ and $y\notin H$. Replace $I$ by $I\cup\{(x,y)\}$.

All other components stay unchanged. The teacher accepts exactly when $H$ meets all three target conditions. An incorrect hypothesis admits a rejecting reply; any such reply rules it out without excluding any correct hypothesis. This specifies a relation, not a decision procedure for arbitrary infinite targets. Several replies can be legal. An implication is directed and asserts neither reachability of $x$ nor unconditional membership of $y$.

## Depends on

- [ICE samples and consistency](ice-sample.md)

## Proof depends on

Negating a target condition gives a witness of the corresponding tag. The old observations remain in the new sample. The rejected hypothesis violates the added observation, while every correct hypothesis satisfies it by the matching target condition. In particular a hypothesis consistent with the old sample cannot be rejected by simply repeating a fact already in it.

## Sources

- Pranav Garg, Christof Löding, P. Madhusudan and Daniel Neider, [*ICE: A Robust Framework for Learning Invariants*](https://madhu.cs.illinois.edu/CAV14ice.pdf), CAV 2014, §3, “Iterative ICE-learning” and “Honesty and Progress”.
