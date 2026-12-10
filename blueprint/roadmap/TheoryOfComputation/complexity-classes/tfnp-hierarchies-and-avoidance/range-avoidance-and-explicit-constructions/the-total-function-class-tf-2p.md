# The total function class TFΣ2P

This page defines the class of total search problems whose solutions can be checked with a single universal quantifier. It is the second-level analogue of TFNP in the polynomial hierarchy.

A search problem $\Pi$ is a relation between inputs $x$ and candidate solutions $y$. The solutions of an input $x$ are the strings $y$ with $(x,y)\in\Pi$. $|x|$ and $|y|$ denote the lengths of the strings $x$ and $y$. $\{0,1\}^{k}$ is the set of binary strings of length $k$. A predicate of the form "$M(x,y,z)$ accepts for every $z\in\{0,1\}^{p(|x|)}$", with $M$ a polynomial-time Turing machine and $p$ a polynomial, lies at the first universal level $\mathrm{coNP}$ of the polynomial hierarchy. So condition (2) below says that the relation $(x,y)\in\Pi$ is decidable in $\mathrm{coNP}$.

**Definition.** A search problem $\Pi$ is in **$\mathrm{TF}\Sigma_2\mathrm{P}$** if it is total and its solutions are verified with one universal quantifier, in the following sense. There are a polynomial $p$ and a polynomial-time Turing machine $M$ such that (1) for every $x$ there is a $y$ with $|y|\le p(|x|)$ and $(x,y)\in\Pi$, and (2) $(x,y)\in\Pi$ holds if and only if $M(x,y,z)$ accepts for every $z\in\{0,1\}^{p(|x|)}$.

## Depends on

- [The universal levels of the polynomial hierarchy](../../time-and-space-complexity-classes/pi-k.md)
- [Search relations](../../total-search-problems/search-rel.md)

## Proof depends on

None.

## Sources

- Robert Kleinberg, Oliver Korten, Daniel Mitropolsky and Christos Papadimitriou, "Total Functions in the Polynomial Hierarchy", ITCS (2021), LIPIcs 185.
- Oliver Korten, "The Hardest Explicit Construction", FOCS (2021), arXiv:2106.00875. Section 2 (Definitions), definition of $\mathrm{TF}\Sigma_2^{\mathrm P}$.
