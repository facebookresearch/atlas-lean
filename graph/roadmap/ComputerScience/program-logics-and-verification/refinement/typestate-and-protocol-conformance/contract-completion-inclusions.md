# Three inclusion tests for contract completion

Let $C=(A,G)$, $C_1=(A_1,G_1)$ and $C_2=(A_2,G_2)$ be saturated contracts on the same behaviour space $B$. Write $\mathcal D(C,C_1)$ for the family of contracts satisfying the implementation and environment conditions for completing $C_1$ to the system specification $C$.

Membership is characterised by three inclusions:

$$
C_2\in\mathcal D(C,C_1)\quad\Longleftrightarrow\quad
A\cap G_2\subseteq A_1\quad\land\quad
A\cap G_1\subseteq A_2\quad\land\quad
G_2\cap G_1\subseteq G.
$$

## Depends on

- [Assume–guarantee contracts over behaviours](behaviour-contract.md)
- [Saturation of a behaviour contract](contract-saturation.md)
- [Implementation and environment conditions for contract completion](contract-completion-conditions.md)

## Proof depends on

- [Environments of a behaviour contract](contract-environments.md)
- [Implementations of a behaviour contract](contract-implementations.md)

## Sources

- I. X. Incer Romeo, [*The Algebra of Contracts*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2022/EECS-2022-99.html), PhD dissertation, UC Berkeley, 2022, UCB/EECS-2022-99, §3.3.3, Lemma 3.3.4, equation (3.10) and proof (pp. 33–34).
