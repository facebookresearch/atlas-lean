# Combining partial aggregates over a partition

Let $B$ be a nonempty finite bag of real numbers. Partition its occurrences into $k\ge 1$ nonempty
parts with bags of values $B_1,\ldots,B_k$. Every occurrence belongs to exactly one part, but equal
values may occur in different parts. Use exact arithmetic, counting repetitions and allowing no nulls.

The count, sum, least value, greatest value and arithmetic mean of the whole bag satisfy

$$
\begin{aligned}
\operatorname{COUNT}(B)&=\sum_{j=1}^k \operatorname{COUNT}(B_j),\\
\operatorname{SUM}(B)&=\sum_{j=1}^k \operatorname{SUM}(B_j),\\
\operatorname{MIN}(B)&=\min_{1\le j\le k}\operatorname{MIN}(B_j),\\
\operatorname{MAX}(B)&=\max_{1\le j\le k}\operatorname{MAX}(B_j),\\
\operatorname{AVG}(B)&=\frac{\sum_{j=1}^k\operatorname{SUM}(B_j)}{\sum_{j=1}^k\operatorname{COUNT}(B_j)}.
\end{aligned}
$$

## Depends on

- [Grouping a finite bag by attributes](grouping-a-finite-bag-by-attributes.md)

## Proof depends on

None.

## Sources

- S. Agarwal et al., [*On the Computation of Multidimensional Aggregates*](https://www2.cs.sfu.ca/CourseCentral/459/han/papers/agarwal96.pdf), VLDB 1996, §1.1, p. 507 (disjoint partitions and the five aggregates).
- J. Gray et al., *Data Cube: A Relational Aggregation Operator Generalizing Group-By, Cross-Tab, and Sub-Totals*, Data Mining and Knowledge Discovery 1(1) (1997), 29–53. Read in the technical report MSR-TR-97-32, [arXiv:cs/0701155v1](https://arxiv.org/pdf/cs/0701155v1): §5, printed report pp. 10–11 (combination rules for distributive and algebraic aggregates).
