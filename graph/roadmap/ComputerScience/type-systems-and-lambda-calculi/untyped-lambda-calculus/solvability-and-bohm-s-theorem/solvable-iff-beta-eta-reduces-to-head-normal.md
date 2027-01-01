# Solvable terms are those that βη-reduce to a head normal form

An untyped λ-term $t$ is [solvable](head-normal-forms-and-solvable-terms.md) if and only if $t \twoheadrightarrow_{\beta\eta} u$ for some [head normal form](head-normal-forms-and-solvable-terms.md) $u$, where $\twoheadrightarrow_{\beta\eta}$ is [βη-reduction](../beta-reduction-and-confluence/eta-reduction-and-beta-eta-conversion.md), the reflexive–transitive closure of one-step β- and η-reduction.

## Depends on

- [Head normal forms and solvable terms](head-normal-forms-and-solvable-terms.md)
- [η-reduction and βη-conversion](../beta-reduction-and-confluence/eta-reduction-and-beta-eta-conversion.md)

## Proof depends on

- [Solvable terms are those with a head normal form](solvability-head-normal-forms-and-head-reduction.md)
- [Solvable terms are the terms typable with a non-trivial intersection type](../intersection-types/solvable-terms-are-typable-in-d-omega.md)
- [Backward η-steps preserve intersection typings up to instantiation](backward-eta-steps-preserve-intersection-typing.md)

## Sources

- J.-L. Krivine, *Lambda-Calculus, Types and Models*, translated from the French by R. Cori, revised online edition, 2011, <https://www.irif.fr/~krivine/articles/Lambda.pdf>: Chapter 4, Section 1, subsection "βη-reduction": Theorem 4.32 and its proof, by induction on the number of β- and η-steps, through Theorem 4.9 and Proposition 4.29.
