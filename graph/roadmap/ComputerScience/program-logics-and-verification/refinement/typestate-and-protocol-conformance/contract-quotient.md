# Quotient of saturated contracts

Let $C=(A,G)$ be the system contract and $C_1=(A_1,G_1)$ the contract for a given component. Assume both are saturated over the same behaviour space $B$.

The *quotient* of $C$ by $C_1$ is the contract

$$
C/C_1=\bigl(A\cap G_1,\ (A_1\cap G)\cup(B\setminus(A\cap G_1))\bigr).
$$

## Depends on

- [Assume–guarantee contracts over behaviours](behaviour-contract.md)
- [Saturation of a behaviour contract](contract-saturation.md)

## Proof depends on

None.

## Sources

- I. X. Incer Romeo, [*The Algebra of Contracts*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2022/EECS-2022-99.html), PhD dissertation, UC Berkeley, 2022, UCB/EECS-2022-99, §3.2.1, Theorem 3.2.5, equation (3.7) (p. 26).
