# Closed observation table

An observation table $(S,E,T)$ over a finite alphabet $\Sigma$ is *closed* if, for every
$s\in S$ and every letter $a\in\Sigma$, some $u\in S$ has
$\operatorname{row}(u)=\operatorname{row}(sa)$. Here $sa$ appends $a$ to $s$, and the
rows are compared on all columns in $E$.

## Depends on

- [Observation table for a regular language](observation-table.md)
- [Row of an observation table](observation-table-row.md)

## Sources

- D. Angluin, *Learning regular sets from queries and counterexamples*, Information and Computation 75(2) (1987), 87–106, §2.1, p. 90. <https://doi.org/10.1016/0890-5401(87)90052-6>
