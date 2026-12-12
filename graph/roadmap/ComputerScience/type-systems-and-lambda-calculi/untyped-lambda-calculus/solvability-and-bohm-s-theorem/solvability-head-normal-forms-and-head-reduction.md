# Solvable terms are those with a head normal form

For every untyped λ-term $t$ the following are equivalent:

1. $t$ is [solvable](head-normal-forms-and-solvable-terms.md);
2. $t$ is β-convertible to a [head normal form](head-normal-forms-and-solvable-terms.md);
3. the [head reduction](head-normal-forms-and-solvable-terms.md) of $t$ is finite, that is, it ends in a head normal form.

## Depends on

- [Beta equivalence in the untyped term model](../../system-f/the-existing-untyped-beta-conversion-term-model/beta-eq.md)
- [Head normal forms and solvable terms](head-normal-forms-and-solvable-terms.md)

## Proof depends on

- [Solvable terms are the terms typable with a non-trivial intersection type](../intersection-types/solvable-terms-are-typable-in-d-omega.md)

## Sources

- J.-L. Krivine, *Lambda-Calculus, Types and Models*, translated from the French by R. Cori, revised online edition, 2011, <https://www.irif.fr/~krivine/articles/Lambda.pdf>: Chapter 2, Section 1, Theorem 2.3 (statement); Chapter 4, Section 1, Theorem 4.9, conditions (i)–(iii), and its proof, which goes through condition (iv), typability with a non-trivial type in system DΩ.
