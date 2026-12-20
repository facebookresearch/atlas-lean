# Compatibility of a contract

Let $K$ be a set of components. Write $\mathcal E(C),\mathcal M(C)\subseteq K$ for the families of environments and implementations that give the semantics of a contract $C$.

The contract is *compatible* if $\mathcal E(C)\ne\varnothing$: there exists an environment accepted by the contract. In the behaviour model this test concerns the family of environments, not the set of behaviours of an environment.

## Depends on

- [Environments of a behaviour contract](contract-environments.md)

## Proof depends on

None.

## Sources

- I. X. Incer Romeo, [*The Algebra of Contracts*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2022/EECS-2022-99.html), PhD dissertation, UC Berkeley, 2022, UCB/EECS-2022-99, §3.3.1 (p. 31, semantic definition of compatibility) and Definitions 2.3.2 and 6.2.2 (pp. 16–17 and 71, behaviour model).
