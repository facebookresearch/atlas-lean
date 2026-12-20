# Parallel composition of saturated contracts

Let $C_1=(A_1,G_1)$ and $C_2=(A_2,G_2)$ be saturated contracts over the same behaviour space $B$. Their *parallel composition* is the contract

$$
C_1\parallel C_2 =
\bigl((A_1\cap A_2)\cup(B\setminus(G_1\cap G_2)),\ G_1\cap G_2\bigr).
$$

## Depends on

- [Assume–guarantee contracts over behaviours](behaviour-contract.md)
- [Saturation of a behaviour contract](contract-saturation.md)

## Proof depends on

None.

## Sources

- I. X. Incer Romeo, [*The Algebra of Contracts*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2022/EECS-2022-99.html), PhD dissertation, UC Berkeley, 2022, UCB/EECS-2022-99, §2.4.1 (p. 19, formula following Definition 2.4.2) and Proposition 6.6.1 (pp. 73–74).
