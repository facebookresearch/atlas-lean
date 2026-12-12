# Reducing ETR-INV to guarding a simple polygon

From an ETR-INV system $\Phi$ in variables $x_1,\ldots,x_n$ one can construct, in polynomial time, a simple polygon $P$ with rational vertices and a guard budget $g$. Every guard set of $P$ has at least $g$ members, and $P$ has a guard set of size $g$ if and only if $\Phi$ is satisfiable.

The construction represents $x_i$ on its own designated horizontal segment. There are rational offsets $d_i$ such that a solution $(x_1,\ldots,x_n)$ can be represented by a guard set of size $g$ with its guard on segment $i$ at $(x_i+d_i,0)$. Conversely, every guard set of size $g$ has exactly one guard on each designated segment and the values read from these guards solve $\Phi$.

## Proof idea

The budget is the sum of the base and gadget lower bounds. Equality forces all the copies of each variable to agree, each addition to hold in both directions, and each inversion product to equal one. Conversely, a satisfying assignment specifies guard positions meeting these bounds.

## Depends on

- [ETR-INV: addition and inversion on a bounded interval](etr-inv.md)
- [The point-guard art gallery problem](point-guard-problem.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [The polygon gadgets for addition and inversion](guard-gadget-construction.md)

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, “The Art Gallery Problem is $\exists\mathbb{R}$-complete,” *Journal of the ACM* 69(1), Article 4, §5.2 and Theorem 54 with its proof (§5.14). [Published article](https://doi.org/10.1145/3486220); [arXiv:1704.06969v4](https://arxiv.org/abs/1704.06969v4), §4.2 and Theorem 45 with its proof (§4.14).
