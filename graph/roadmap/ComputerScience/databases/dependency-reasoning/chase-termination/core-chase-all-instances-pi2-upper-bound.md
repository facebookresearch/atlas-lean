# Core chase termination on all null-free databases belongs to Π⁰₂

Fix pairwise disjoint, countably infinite, effectively indexed supplies of predicate symbols, variables, constants, and labeled nulls. Each predicate has a computable arity in $\mathbb N$, with arity zero allowed. Use computable encodings and decodings by natural numbers for finite rule sets, databases, and their pairs, with decidable sets of valid codes. The set of valid codes of finite sets $\Sigma$ of tuple-generating dependencies, with constants allowed, for which every core chase sequence with $\Sigma$ from every null-free database is finite belongs to $\Pi^0_2$. A null-free database is a finite set of variable-free relational facts whose arguments are constants; its predicates may come from anywhere in the ambient predicate supply, not just from those occurring in $\Sigma$.

## Depends on

- [Chase variants and their termination classes](chase-variants-and-termination-classes.md)
- [The arithmetical class $\Pi_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [Core chase termination on a given database is recursively enumerable](core-chase-instance-termination-is-re.md)
- [Existential and universal core chase termination agree on a database](core-chase-termination-quantifiers-agree.md)

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, "Restricted Chase Termination: You Want More than Fairness", Proceedings of the ACM on Management of Data 3(2) (PODS), 2025, doi:10.1145/3725246, arXiv:2505.16551v1, Section 2, Table 1 (Core, Rule Set), and Section 3, pp. 109:5–109:6 (quantifier agreement and oracle upper bound).
