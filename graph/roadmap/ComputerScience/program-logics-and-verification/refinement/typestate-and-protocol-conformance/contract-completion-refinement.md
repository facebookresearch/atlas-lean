# Contract completion by refinement

Let $C$ be a system contract and $C_1$ a component contract, both saturated over a behaviour space $B$. Let $\mathcal D(C,C_1)$ be the family of completions defined by the implementation and environment conditions.

For every saturated contract $C_2$ over $B$, those conditions hold exactly when composing $C_2$ with $C_1$ gives a refinement of $C$:

$$
C_2\in\mathcal D(C,C_1)\quad\Longleftrightarrow\quad C_2\parallel C_1\le C.
$$

## Depends on

- [Saturation of a behaviour contract](contract-saturation.md)
- [Refinement of saturated contracts](contract-refinement.md)
- [Parallel composition of saturated contracts](contract-composition.md)
- [Implementation and environment conditions for contract completion](contract-completion-conditions.md)

## Proof depends on

- [The least system contract for two components](contract-composition-least.md)
- [Environments of a behaviour contract](contract-environments.md)
- [Implementations of a behaviour contract](contract-implementations.md)

## Sources

- I. X. Incer Romeo, [*The Algebra of Contracts*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2022/EECS-2022-99.html), PhD dissertation, UC Berkeley, 2022, UCB/EECS-2022-99, Definitions 3.3.1–3.3.2 and Lemma 3.3.3 (pp. 32–33), in the assume–guarantee setting of §3.3.3 (pp. 33–34).
