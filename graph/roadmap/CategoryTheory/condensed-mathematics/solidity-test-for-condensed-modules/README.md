# Solidity test for condensed modules

Fix a universe $u$, a ring $R$ in universe $u+1$, and a condensed $R$-module $A$. For a profinite space $S$ in universe $u$, let $P(S)$ be the free condensed $R$-module on $S$ and $K(S)$ the value on $S$ of the right Kan extension of free condensed modules on finite sets along their inclusion into profinite spaces. The solidity predicate in Mathlib requires that for every such $S$, precomposition with the canonical natural comparison map $P(S)\to K(S)$ induce a bijection from maps $K(S)\to A$ to maps $P(S)\to A$.

## Idea

The test asks about maps into the particular module $A$. Its use of $K(S)$ as a test object does not assert that $K(S)$ itself passes the test.

## Statements

- [Solidity test for condensed modules](statement.md) — `CondensedMod.IsSolid`.
- [Extending free modules from finite sets](profinite-right-kan-extension.md) — constructs the target of the comparison map used in the solidity test.
