# Conjunction of saturated contracts

Let $C_1=(A_1,G_1)$ and $C_2=(A_2,G_2)$ be saturated contracts on a common behaviour space $B$. Their *conjunction* takes the union of the assumptions and the intersection of the guarantees:

$$
C_1\wedge C_2=(A_1\cup A_2,\ G_1\cap G_2).
$$

## Depends on

- [Assume–guarantee contracts over behaviours](behaviour-contract.md)
- [Saturation of a behaviour contract](contract-saturation.md)

## Proof depends on

None.

## Sources

- I. X. Incer Romeo, [*The Algebra of Contracts*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2022/EECS-2022-99.html), PhD dissertation, UC Berkeley, 2022, UCB/EECS-2022-99, §6.5 (p. 73, formula for conjunction), with the canonical-form convention following Definition 6.2.5 (p. 72).
