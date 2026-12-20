# Grouping a finite bag by attributes

Let $R$ be a finite bag of rows on a finite set of attributes $S$, with values in a set $D$ and no nulls.
Fix grouping attributes $G \subseteq S$ and an ordered list $A$ of argument attributes from $S$.
For a row $t$, write $t|_G$ for its restriction to $G$ and $t[A]$ for its tuple of entries in list order.
Let $F$ assign a value in a result set $E$ to each nonempty finite bag of such argument tuples.

For each key $g$ occurring as $t|_G$ in $R$, form the bag $B_g$ by taking one copy of $t[A]$ for
every occurrence of a row $t$ with $t|_G=g$. With $A$ understood, the grouped bag
$\gamma_{G;F}(R)$ contains one copy of $(g,F(B_g))$ for each such $g$ and no other rows.
The last component occupies a fresh attribute.

Only occurring keys count, even for $G=\varnothing$: in that case the empty tuple is the single key
if $R$ is nonempty. An empty input gives no rows for any $G$.

For a single real-valued argument, identify each one-entry tuple with its entry. For a group with
argument bag $B$ consisting of $x_1,\ldots,x_n$ including repetitions, where $n\ge 1$, the standard
choices of $F$ in exact arithmetic are

$$
\begin{aligned}
\operatorname{COUNT}(B)&=n, & \operatorname{SUM}(B)&=\sum_{i=1}^n x_i,\\
\operatorname{MIN}(B)&=\min_{1\le i\le n}x_i, & \operatorname{MAX}(B)&=\max_{1\le i\le n}x_i,\\
\operatorname{AVG}(B)&=\frac{\operatorname{SUM}(B)}{\operatorname{COUNT}(B)}.
\end{aligned}
$$

## Depends on

- [Bag relations and bag relational algebra](../bag-relations-and-bag-relational-algebra.md)

## Proof depends on

None.

## Sources

- J. Gray et al., *Data Cube: A Relational Aggregation Operator Generalizing Group-By, Cross-Tab, and Sub-Totals*, Data Mining and Knowledge Discovery 1(1) (1997), 29–53. Read in the technical report MSR-TR-97-32, [arXiv:cs/0701155v1](https://arxiv.org/pdf/cs/0701155v1): §1.1 and Figure 2, printed report p. 2 (partition by attributes), and §1.2, printed report p. 3 (average).
- S. Cohen, W. Nutt and Y. Sagiv, [*Deciding Equivalences among Conjunctive Aggregate Queries*](https://www.inf.unibz.it/~nutt/Teaching/CL0910/CLPapers/cohenEtAl-JACM-07.pdf), Journal of the ACM 54(2), Article 5 (2007), §3.2, pp. 11–12 (count, sum and extrema).
- I. Eldar, N. Carmeli and B. Kimelfeld, [*Direct Access for Answers to Conjunctive Queries with Aggregation*](https://arxiv.org/pdf/2303.05327v4), Logical Methods in Computer Science 22(2) (2026), §2, p. 9:6 (bag of argument tuples for each answer key). Here the input occurrences take the place of the satisfying assignments in that definition.
