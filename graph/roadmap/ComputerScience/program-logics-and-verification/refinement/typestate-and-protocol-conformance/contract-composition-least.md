# The least system contract for two components

Let $C_1$ and $C_2$ be saturated contracts over the same behaviour space $B$. Consider the saturated system contracts $C$ on $B$ for which $C_2\in\mathcal D(C,C_1)$: implementations must compose to an implementation of $C$, and each implementation in a system environment must provide an environment for the other component.

The parallel composition $C_1\parallel C_2$ is the least of these system contracts in the refinement order. That is,

$$
C_2\in\mathcal D(C_1\parallel C_2,C_1)
\quad\text{and}\quad
\forall C,\quad C_2\in\mathcal D(C,C_1)\ \Longrightarrow\ C_1\parallel C_2\le C,
$$

where $C$ ranges over saturated contracts on $B$.

## Depends on

- [Saturation of a behaviour contract](contract-saturation.md)
- [Refinement of saturated contracts](contract-refinement.md)
- [Parallel composition of saturated contracts](contract-composition.md)
- [Implementation and environment conditions for contract completion](contract-completion-conditions.md)

## Proof depends on

- [Environments of a behaviour contract](contract-environments.md)
- [Implementations of a behaviour contract](contract-implementations.md)

## Sources

- I. X. Incer Romeo, [*The Algebra of Contracts*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2022/EECS-2022-99.html), PhD dissertation, UC Berkeley, 2022, UCB/EECS-2022-99, §6.6 (composition principle and Proposition 6.6.1 with proof, pp. 73–74); see also Definition 2.4.2 (p. 19).
