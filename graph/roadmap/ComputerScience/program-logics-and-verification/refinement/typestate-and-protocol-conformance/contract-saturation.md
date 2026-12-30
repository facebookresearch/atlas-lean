# Saturation of a behaviour contract

Let $C=(A,G)$ be a contract over a behaviour space $B$. Its *saturation* keeps the assumption and adds to the guarantee every behaviour outside the assumption:

$$
\operatorname{sat}(C)=(A,\ G\cup(B\setminus A)).
$$

A contract is in *saturated* or *canonical* form when $A\cup G=B$.

## Depends on

- [Assume–guarantee contracts over behaviours](behaviour-contract.md)

## Proof depends on

None.

## Sources

- I. X. Incer Romeo, [*The Algebra of Contracts*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2022/EECS-2022-99.html), PhD dissertation, UC Berkeley, 2022, UCB/EECS-2022-99, §3.2 (p. 24, saturation map) and Definition 6.2.5 (p. 72, canonical form).
