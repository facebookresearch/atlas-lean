# Row of an observation table

Let $(S,E,T)$ be an observation table over a finite alphabet $\Sigma$. For each word
$t\in S\cup S\Sigma$, its *row* is the function $\operatorname{row}(t):E\to\{0,1\}$
whose value at a column $e\in E$ is $T(te)$, with $te$ the concatenation of $t$ and $e$.

## Depends on

- [Observation table for a regular language](observation-table.md)

## Sources

- D. Angluin, *Learning regular sets from queries and counterexamples*, Information and Computation 75(2) (1987), 87–106, §2.1, p. 90. <https://doi.org/10.1016/0890-5401(87)90052-6>
