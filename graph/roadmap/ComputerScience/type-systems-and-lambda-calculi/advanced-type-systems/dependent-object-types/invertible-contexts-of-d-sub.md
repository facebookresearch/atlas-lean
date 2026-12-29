# Invertible contexts of D<:

**Definition.** A context $\Gamma$ of [The calculus D<:](the-calculus-d-sub.md) is *invertible* when it satisfies these four conditions:

1. $\Gamma$ assigns $\bot$ to no variable;
2. $\Gamma$ assigns to no variable a type declaration whose upper bound is $\bot$;
3. $\Gamma$ assigns to no variable a type declaration whose upper bound is itself a type declaration;
4. whenever $\Gamma$ assigns a type declaration $\{A : S .. U\}$ to a variable, its lower bound is $S = \bot$.

## Depends on

- [The calculus D<:](the-calculus-d-sub.md)

## Proof depends on

None.

## Sources

- Jason Z. S. Hu and Ondřej Lhoták, "Undecidability of $D_{<:}$ and its decidable fragments", *Proceedings of the ACM on Programming Languages* 4(POPL), 30 pages, 2020, <https://doi.org/10.1145/3371077>; read in arXiv:1908.05294v1, <https://arxiv.org/abs/1908.05294v1>, whose page labels are used: Section 4.4, the bad-bounds derivation, pp. 1:7–1:8, and Definition 9, p. 1:8.
