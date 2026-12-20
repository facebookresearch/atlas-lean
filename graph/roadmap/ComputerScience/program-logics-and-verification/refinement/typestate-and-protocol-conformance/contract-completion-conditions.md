# Implementation and environment conditions for contract completion

Fix a saturated system contract $C$ and a saturated component contract $C_1$ over a common behaviour space $B$. Write $\mathcal E(D)$ and $\mathcal M(D)$ for the environments and implementations of a contract $D$ on $B$.

Let $\mathcal D(C,C_1)$ consist of the saturated contracts $C_2$ on $B$ that satisfy the following conditions. For every $E\in\mathcal E(C)$, $M_1\in\mathcal M(C_1)$ and $M_2\in\mathcal M(C_2)$, all three requirements must hold:

1. $M_1\cap E\in\mathcal E(C_2)$.
2. $M_2\cap E\in\mathcal E(C_1)$.
3. $M_2\cap M_1\in\mathcal M(C)$.

The environment $E$ in these tests is an environment of the system contract, not a separately chosen environment for each component.

## Depends on

- [Assume–guarantee contracts over behaviours](behaviour-contract.md)
- [Saturation of a behaviour contract](contract-saturation.md)
- [Environments of a behaviour contract](contract-environments.md)
- [Implementations of a behaviour contract](contract-implementations.md)

## Proof depends on

None.

## Sources

- I. X. Incer Romeo, [*The Algebra of Contracts*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2022/EECS-2022-99.html), PhD dissertation, UC Berkeley, 2022, UCB/EECS-2022-99, Definition 3.3.2 (p. 32, the three conditions), §3.3.3 (pp. 33–34, interpretation for saturated contracts) and Definition 2.3.5 (p. 17, component composition).
