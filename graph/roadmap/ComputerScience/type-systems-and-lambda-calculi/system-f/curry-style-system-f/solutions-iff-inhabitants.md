# The goal type is inhabited exactly when the constraints have a positive integer solution

For every finite system $A$ of constraints $a=1$, $a=b+c$ or $a=b\cdot c$,
let $\Delta_A$ be its six-assumption System F environment and $q$ the
distinguished goal variable. Then

$$
A\text{ has a solution in positive integers}
\quad\Longleftrightarrow\quad
\Delta_A\vdash M:q\text{ for some Church-style term }M.
$$

The term may use the assumptions in $\Delta_A$ and may instantiate universal
types with arbitrary System F types, not just type variables.

## Depends on

- [System F types for positive integer constraints](positive-constraint-types.md)
- [The System F environment of a constraint system](constraint-environment.md)
- [System F inhabitation with assumptions](inhabitation-with-assumptions.md)
- [Scoped types of pure System F](../scoped-pure-system-f/ty.md)
- [Term variable contexts of System F](../scoped-pure-system-f/ctx.md)
- [Scoped terms of pure System F](../scoped-pure-system-f/tm.md)
- [Extrinsic typing of pure System F terms](../the-five-typing-rules-of-pure-system-f/typing.md)

## Proof depends on

- [Strong normalization of System F](../../normalization-and-logical-relations/strong-normalization-of-system-f.md)
- [Subject reduction for full reduction in System F](../full-reduction-and-subject-reduction-for-pure-sy/preservation.md)
- Existence of a $\beta$-normal, $\eta$-long inhabitant whenever a type is inhabited in a given environment. In this form an arrow goal begins with a term abstraction, a universal goal with a type abstraction, and a variable goal with a head variable applied to types and recursively long normal arguments.

## Sources

- A. Dudenhefner and J. Rehof, [*A Simpler Undecidability Proof for System F Inhabitation*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol130-types2018/LIPIcs.TYPES.2018.2/LIPIcs.TYPES.2018.2.pdf), TYPES 2018, LIPIcs 130 (2019), §2, Definition 5 and the text around Definition 8, p. 2:3, for typing and the long normal form prerequisite; §3, p. 2:4, for the equivalence, §3.1, Theorem 19, p. 2:6, for the forward direction and §3.2, Theorem 27, pp. 2:8–2:9, for the converse.
