# Quadratic pairwise joins for a triangle with odd input sizes

Consider the triangle query $Q = R(A,B) \bowtie S(B,C) \bowtie T(A,C)$ on three distinct
attributes $A,B,C$. For any positive odd integer $N$, put $h=(N-1)/2$. In the displayed
attribute order, take each of $R,S,T$ to be the same set of pairs

$$
\{(0,j): j=0,\ldots,h\} \cup \{(j,0): j=0,\ldots,h\}.
$$

Each input has $N$ tuples, and the joins of two distinct inputs all have the same size:

$$
|R \bowtie S| = |R \bowtie T| = |S \bowtie T| = \frac{(N+1)^2}{4}+\frac{N-1}{2}.
$$

The full join has $(3N-1)/2$ tuples. For comparison, the [AGM output-size bound for join queries](../../../join-processing/agm-output-size-bound-for-join-queries.md)
for the triangle is $N^{3/2}$ on arbitrary inputs of $N$ tuples each.

## Depends on

- [Natural join queries, their hypergraphs and fractional edge covers](../../../join-processing/natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)
- [Natural join](../../../../relational-algebra/join.md)

## Proof depends on

- [AGM output-size bound for join queries](../../../join-processing/agm-output-size-bound-for-join-queries.md)

## Sources

- H. Q. Ngo, E. Porat, C. Ré and A. Rudra, [*Worst-case Optimal Join Algorithms*](https://cse.buffalo.edu/faculty/atri/papers/algos/paper49.Ngo.pdf), PODS 2012, §2.1, Example 1 and the paragraph immediately before it, p. 40.
