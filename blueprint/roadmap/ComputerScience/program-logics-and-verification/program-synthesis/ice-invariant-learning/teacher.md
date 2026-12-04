# ICE feedback for an incorrect invariant

For an ICE target $(P,N,R)$ and a hypothesis $H$, failure of correctness admits at least one of the following witnesses: a positive state in $P\setminus H$, a negative state in $H\cap N$, or an implication $(x,y)\in R$ with $x\in H$ and $y\notin H$. Adding that observation to the corresponding sample component rules out $H$ but does not rule out any hypothesis correct for the full target. A teacher may choose any available witness; the implication does not assert that $x$ is reachable.

## Depends on

- [ICE samples and consistency](ice-sample.md)

## Proof depends on

Negate the three target conditions. Every correct hypothesis satisfies the added fact by the corresponding condition, while the rejected one violates it.

## Sources

- Pranav Garg, Christof Löding, P. Madhusudan and Daniel Neider, [*ICE: A Robust Framework for Learning Invariants*](https://madhu.cs.illinois.edu/CAV14ice.pdf), CAV 2014, §3, “Iterative ICE-learning” and “Honesty and Progress”.
