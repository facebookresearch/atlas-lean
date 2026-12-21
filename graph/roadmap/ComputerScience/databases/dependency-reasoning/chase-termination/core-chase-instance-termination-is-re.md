# Core chase termination on a given database is recursively enumerable

Fix pairwise disjoint, countably infinite, effectively indexed supplies of predicate symbols, variables, constants, and labeled nulls. Each predicate has a computable arity in $\mathbb N$, with arity zero allowed. Use computable encodings and decodings by natural numbers for finite rule sets, databases, and their pairs, with decidable sets of valid codes. A database is a finite set of variable-free relational facts whose arguments are constants. The set of valid codes of pairs $(\Sigma,D)$ for which there exists a finite core chase sequence with $\Sigma$ from $D$ is recursively enumerable; equivalently, its complement in $\mathbb N$ is in $\Pi^0_1$. Here $\Sigma$ ranges over all finite sets of tuple-generating dependencies with constants allowed, and $D$ ranges over all databases over the ambient predicate supply, including databases with predicates absent from $\Sigma$.

## Depends on

- [Chase variants and their termination classes](chase-variants-and-termination-classes.md)
- [The arithmetical class $\Pi_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

None.

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, "Restricted Chase Termination: You Want More than Fairness", Proceedings of the ACM on Management of Data 3(2) (PODS), 2025, doi:10.1145/3725246, arXiv:2505.16551v1, Section 2 and Section 3, pp. 109:5–109:6 (semidecision by chase simulation).
