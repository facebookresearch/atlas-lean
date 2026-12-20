# Invertible contexts for D<: subtyping

A well-formed $D_{<:}$ context $\Gamma$ is **invertible** if its variable bindings satisfy all four syntactic conditions:

1. No variable is assigned $\bot$.
2. No variable is assigned $\{A:S..\bot\}$ for any type $S$.
3. No variable is assigned $\{A:T..\{A:S..U\}\}$ for any types $T,S,U$.
4. Whenever a variable is assigned $\{A:S..U\}$, its lower bound $S$ is $\bot$.

These conditions concern the types written in the bindings, not all the supertypes assignable by subsumption.

## Depends on

- [The calculus D<:](../the-calculus-d-sub.md)

## Proof depends on

None.

## Sources

- Hu and Lhoták, [“Undecidability of $D_{<:}$ and Its Decidable Fragments”](https://doi.org/10.1145/3371077), *PACMPL* 4 (POPL), 2020, §4.4, Definition 9, p. 9:8.
