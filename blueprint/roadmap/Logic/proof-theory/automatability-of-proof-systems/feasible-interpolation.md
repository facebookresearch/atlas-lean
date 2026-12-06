# Feasible interpolation

Let $F = A_0(x, z) \wedge A_1(y, z)$ be an unsatisfiable formula whose variables split into shared variables $z$ and private variables $x$ of $A_0$ and $y$ of $A_1$. For every assignment $\alpha$ to $z$, $A_0(x, \alpha)$ or $A_1(y, \alpha)$ is unsatisfiable. An **interpolation function** for $F$ is a Boolean function $f$ of $z$ such that $f(\alpha) = 0$ only if $A_0(x, \alpha)$ is unsatisfiable and $f(\alpha) = 1$ only if $A_1(y, \alpha)$ is unsatisfiable. When both are unsatisfiable, either value is allowed.

A propositional proof system $S$, refuting formulas of its own language, **admits feasible interpolation** if, whenever $S$ has a polynomial-size refutation of such a formula $F$, some interpolation function for $F$ has a polynomial-size circuit. Precisely: for every family of such formulas $F_n$ with $S$-refutations of size polynomial in the size of $F_n$, interpolation functions for the $F_n$ are computed by circuits of size polynomial in the size of $F_n$.

## Expansion

- The circuits only have to exist. They need not be computable from the refutation, so this is a nonuniform property.
- Some formulations require an interpolation circuit to be constructed from the refutation in polynomial time. That version implies this one.
- Sizes are numbers of symbols.

## Depends on

- Finite Boolean circuits on the shared variables, with size measured by a fixed finite gate basis.
- [Cook–Reckhow propositional proof systems](../../propositional-logic/propositional-proof-complexity/cookreckhow-propositional-proof-systems.md)

## Proof depends on

None.

## Sources

- M. L. Bonet, T. Pitassi, R. Raz, "On interpolation and automatization for Frege systems", SIAM Journal on Computing 29(6) (2000) 1939-1967, doi:10.1137/S0097539798353230. Section 1, pp. 1939–1940: the split formula $A_0(x, z) \wedge A_1(y, z)$, interpolation functions and feasible interpolation.
