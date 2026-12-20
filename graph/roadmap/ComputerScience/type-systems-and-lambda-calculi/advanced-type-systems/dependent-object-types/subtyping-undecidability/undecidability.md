# Undecidability of original D<: subtyping

There is no algorithm which, for every well-formed $D_{<:}$ context $\Gamma$ and every pair of types $S,U$ closed in $\Gamma$, halts and correctly decides whether the original rules derive $\Gamma\vdash S<:U$.

## Depends on

- [The calculus D<:](../the-calculus-d-sub.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Undecidability of F-sub subtyping already without arrows](../../subtyping-in-full-f-sub-is-undecidable.md)
- [Subtyping is preserved and reflected on the arrow-free translation](subtyping-reduction.md)

## Sources

- Hu and Lhoták, [“Undecidability of $D_{<:}$ and Its Decidable Fragments”](https://doi.org/10.1145/3371077), *PACMPL* 4 (POPL), 2020, §2 (scope and well-formedness), §4.3, Theorem 5, and §4.6, Theorem 13, p. 9:13.
