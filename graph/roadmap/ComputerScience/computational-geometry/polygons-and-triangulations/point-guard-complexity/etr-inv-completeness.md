# ETR-INV is $\exists\mathbb{R}$-complete

Deciding whether the equations of an ETR-INV instance admit a simultaneous solution in $[1/2,2]$ is $\exists\mathbb{R}$-complete under polynomial-time many-one reductions.

## Proof idea

For membership, existentially quantify the variables and conjoin the equations with their interval constraints. For hardness, the authors reduce ETR to unrestricted arithmetic equations and then to the bounded addition and inversion equations.

## Depends on

- [ETR-INV: addition and inversion on a bounded interval](etr-inv.md)
- [The complexity class $\exists\mathbb{R}$](existential-real-complexity.md)

## Proof depends on

- [The arithmetic reductions from ETR to ETR-INV](bounded-arithmetic-reductions.md)

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, “The Art Gallery Problem is $\exists\mathbb{R}$-complete,” *Journal of the ACM* 69(1), Article 4, Theorem 16 and its proof. [Published article](https://doi.org/10.1145/3486220); [arXiv:1704.06969v4](https://arxiv.org/abs/1704.06969v4), Theorem 7 and its proof.
