# Answer-preserving map from PARTITION to the (k, R, C)-DataSAIL problem

Let $k \ge 2$
and $R \ge 1$ and $C$ be natural numbers and let $a$ be a list of natural numbers with sum $S$.
The encoded instance `fromPartition k a` has, when $S > 0$, one element of entity type $0$,
no class and cardinality $2 a_j$ for each nonzero entry $a_j$ of $a$ and $k - 2$ further such
elements of cardinality $S$, and no element when $S = 0$; all its similarities are $0$, its
split fractions are $1/k$, its tolerances are $\epsilon = \delta = 0$ and its leakage threshold
is $0$. Then the (k, R, C)-DataSAIL decision problem `dataSAILDec k R C` accepts the encoding of
`fromPartition k a` exactly when PARTITION (`partitionDec`) accepts the encoding of $a$, that
is, exactly when some sublist of $a$ has sum $S / 2$.

## Sources

- the (k, R, C)-DataSAIL problem of R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information leakage with DataSAIL", Nature Communications 16 (2025), 3337, Eqs. (2)–(6), and PARTITION, problem [SP12] of M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979).
