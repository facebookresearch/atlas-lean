# Implementations of a behaviour contract

Let $C=(A,G)$ be a contract over a behaviour space $B$ and $\mathcal E(C)$ its family of environments. A component $M\subseteq B$ *implements* $C$ if, in every environment of $C$, its composition with that environment satisfies the guarantee $G$. Components on this common space compose by intersection, so the family of implementations is

$$
\mathcal M(C)=\{M\subseteq B\mid \forall E\in\mathcal E(C),\ M\cap E\subseteq G\}.
$$

## Depends on

- [Assume–guarantee contracts over behaviours](behaviour-contract.md)
- [Environments of a behaviour contract](contract-environments.md)

## Proof depends on

None.

## Sources

- I. X. Incer Romeo, [*The Algebra of Contracts*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2022/EECS-2022-99.html), PhD dissertation, UC Berkeley, 2022, UCB/EECS-2022-99, Definitions 2.3.3 and 2.3.5 (p. 17) and 6.2.3 (p. 71).
