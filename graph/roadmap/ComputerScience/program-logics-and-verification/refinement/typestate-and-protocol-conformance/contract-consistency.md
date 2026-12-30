# Consistency of a contract

Let $K$ be a set of components. In the semantic description of a contract $C$ by two families $\mathcal E(C),\mathcal M(C)\subseteq K$, the first family consists of its environments and the second of its implementations.

The contract is *consistent* if $\mathcal M(C)\ne\varnothing$: there exists a component that implements it. In the behaviour model the set tested for nonemptiness is the family of implementations, not the set of behaviours of an implementation.

## Depends on

- [Implementations of a behaviour contract](contract-implementations.md)

## Proof depends on

None.

## Sources

- I. X. Incer Romeo, [*The Algebra of Contracts*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2022/EECS-2022-99.html), PhD dissertation, UC Berkeley, 2022, UCB/EECS-2022-99, §3.3.1 (p. 31, semantic definition of consistency) and Definitions 2.3.2 and 6.2.3 (pp. 16–17 and 71, behaviour model).
