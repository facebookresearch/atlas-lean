# DatalogMTL programs with diamonds in rule heads

A datalogMTL program is a finite set of rules $H\leftarrow A_1\wedge\cdots\wedge A_k$ with $k\ge 1$. Each body conjunct is a [metric atom](datalogmtl-metric-atoms.md) or an inequality $\tau\ne\tau'$ between individual terms. An inequality holds when the assigned individuals differ. Every variable in the head must also occur in the body.

The head is either $\bot$, which is always false, or an atom built from $\top$ or a relational atom using only future and past boxes. In **datalogMTL with diamond heads** ($\mathrm{datalogMTL}^{\Diamond}$), future and past diamonds are also allowed in this head grammar; until and since are not. A program is *propositional* when its predicate symbols have arity zero.

## Depends on

- [Metric atoms of datalogMTL](datalogmtl-metric-atoms.md)

## Proof depends on

None (definition).

## Sources

- S. Brandt, E. Güzel Kalaycı, V. Ryzhikov, G. Xiao and M. Zakharyaschev, [“Querying Log Data with Metric Temporal Logic”](https://doi.org/10.1613/jair.1.11229), *Journal of Artificial Intelligence Research* 62 (2018), §2, pp. 834–835 (rules, variables and inequalities), p. 837 (a propositional variable is a zero-arity predicate), and §3, p. 846, paragraph immediately before Theorem 10 (extension of the head grammar).
