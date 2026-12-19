# The data cube operator

The data cube generalises SQL's GROUP BY from one grouping to all of them at once: for $N$ grouping attributes it aggregates over every subset of them, marking the aggregated-away attributes with a special value ALL. Roll-ups, cross-tabulations and sub-totals are all slices of the cube.

**Definition.** Let $R$ be a finite non-empty bag of tuples $(a_1, \ldots, a_N, m)$ with $a_i \in D_i$ (dimension attributes) and $m \in M$ (a measure), and let $F$ map finite non-empty bags over $M$ to values. Let $\mathrm{ALL}$ be a symbol in no $D_i$. For $S \subseteq \{1, \ldots, N\}$ and a tuple $u \in \pi_S(R)$ (a value combination of the attributes in $S$ occurring in $R$), the *cell* $\mathrm{cell}_S(u)$ is the tuple $c$ with $c_i = u_i$ for $i \in S$ and $c_i = \mathrm{ALL}$ for $i \notin S$, carrying the aggregate

$$
F\bigl(\{\!\{\, m : (a, m) \in R,\ a_i = u_i \text{ for all } i \in S \,\}\!\}\bigr).
$$

The *group-by on $S$* has one cell per **distinct key** $u\in\pi_S(R)$; equal rows in $R$ still contribute separately to the bag passed to $F$. For $S=\emptyset$ there is exactly one key, the empty tuple, because $R$ is non-empty. Its cell has ALL in every coordinate and aggregates all input occurrences. No value of $F$ on an empty bag is needed. The result is

$$
\mathrm{CUBE}(R, F) = \bigcup_{S \subseteq \{1, \ldots, N\}} \text{group-by on } S .
$$

The group-by on $\{1, \ldots, N\}$ is the ordinary GROUP BY (the *core*); the other $2^N - 1$ group-bys are the *super-aggregates*. For an ordered attribute list, ROLLUP keeps only the $N + 1$ group-bys on the prefixes $\{1, \ldots, j\}$, $0 \le j \le N$.

**Proposition (full cube).** Suppose the input contains every combination of the observed dimension values. If dimension $i$ has $C_i$ distinct values, then

$$
|\mathrm{CUBE}(R,F)| = \prod_{i=1}^{N}(C_i+1).
$$

**Proof.** In coordinate $i$ choose one of the $C_i$ observed values or choose ALL. The full-product hypothesis ensures that each resulting key occurs in its group-by. Different keys give different cells because ALL is distinct from every dimension value. Multiplying the numbers of choices gives the stated count. $\square$

**Example.** A sales table with $2$ models, $3$ years and $3$ colours, one row for each of the $18$ combinations, has a cube of $3 \cdot 4 \cdot 4 = 48$ rows.

## Depends on

None.

## Proof depends on

None.

## Sources

- Jim Gray, Surajit Chaudhuri, Adam Bosworth, Andrew Layman, Don Reichart, Murali Venkatrao, Frank Pellow and Hamid Pirahesh, "Data Cube: A Relational Aggregation Operator Generalizing Group-By, Cross-Tab, and Sub-Totals", *Data Mining and Knowledge Discovery* 1(1):29–53, 1997, [source text](https://doi.org/10.1023/A:1009726021843); read in the Microsoft Research technical report version MSR-TR-97-32, [source text](https://arxiv.org/abs/cs/0701155): Section 3, "CUBE and ROLLUP Operators": the cube as the union of the GROUP BY on all subsets of the grouping attributes with ALL substituted, the count of $2^N - 1$ super-aggregates, the cardinality $\prod(C_i + 1)$ and the 18-row SALES table with its 48-row cube, ROLLUP as the prefix group-bys, printed technical report pp. 5–6, especially Figure 4 and the cardinality paragraph on p. 6 (PDF p. 9); see also p. 10.
