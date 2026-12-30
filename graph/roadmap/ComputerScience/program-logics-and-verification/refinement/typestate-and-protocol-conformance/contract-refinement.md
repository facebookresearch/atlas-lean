# Refinement of saturated contracts

Let $C_1=(A_1,G_1)$ and $C_2=(A_2,G_2)$ be saturated contracts over the same behaviour space $B$. Write $C_1\le C_2$ when $C_1$ refines $C_2$. The *refinement order* compares assumptions by reverse inclusion and guarantees by inclusion:

$$
C_1\le C_2\quad\Longleftrightarrow\quad A_2\subseteq A_1\ \text{ and }\ G_1\subseteq G_2.
$$

## Depends on

- [Assume–guarantee contracts over behaviours](behaviour-contract.md)
- [Saturation of a behaviour contract](contract-saturation.md)

## Proof depends on

None.

## Sources

- I. X. Incer Romeo, [*The Algebra of Contracts*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2022/EECS-2022-99.html), PhD dissertation, UC Berkeley, 2022, UCB/EECS-2022-99, Definition 6.2.5 and §6.3 (p. 72, order in canonical form).
