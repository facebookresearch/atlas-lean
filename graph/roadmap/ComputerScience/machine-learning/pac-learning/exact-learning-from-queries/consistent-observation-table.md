# Consistent observation table

An observation table $(S,E,T)$ over a finite alphabet $\Sigma$ is *consistent* if, for all
$s,t\in S$ and each letter $a\in\Sigma$,

$$
\operatorname{row}(s)=\operatorname{row}(t)
\quad\Longrightarrow\quad
\operatorname{row}(sa)=\operatorname{row}(ta).
$$

Here $sa$ and $ta$ append $a$ to the respective words. Equality of rows means agreement on
every column in $E$.

## Depends on

- [Observation table for a regular language](observation-table.md)
- [Row of an observation table](observation-table-row.md)

## Sources

- D. Angluin, *Learning regular sets from queries and counterexamples*, Information and Computation 75(2) (1987), 87–106, §2.1, p. 90. <https://doi.org/10.1016/0890-5401(87)90052-6>
