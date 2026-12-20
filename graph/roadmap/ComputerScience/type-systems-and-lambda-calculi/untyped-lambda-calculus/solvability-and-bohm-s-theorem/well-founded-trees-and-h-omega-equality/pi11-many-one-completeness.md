# Π¹₁-completeness under many-one reductions

A set $C\subseteq\mathbb N$ is **$\Pi^1_1$-complete under computable many-one reductions** when both
conditions hold:

1. $C$ is lightface $\Pi^1_1$: membership is definable by universal set quantification over an arithmetical
   formula, without a set parameter.
2. For every lightface $\Pi^1_1$ set $A\subseteq\mathbb N$, there is a total computable $g:\mathbb N\to\mathbb N$
   such that $n\in A$ if and only if $g(n)\in C$, for all $n$. This second condition alone is hardness.

These are [many-one reductions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Reduce.lean#L41 "ManyOneReducible"); $g$ need not be injective.

## Depends on

- [Analytical hierarchy](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Sources

- W. Dean and A. Naibo, [“Recursive Functions”](https://plato.stanford.edu/archives/fall2024/entries/recursive-functions/), *Stanford Encyclopedia of Philosophy*, Fall 2024, Definitions 3.3 and 3.18, and Proposition 3.12 (membership and many-one hardness).
