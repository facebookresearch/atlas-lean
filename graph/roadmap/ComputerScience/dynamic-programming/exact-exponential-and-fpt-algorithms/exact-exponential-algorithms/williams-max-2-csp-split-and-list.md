# Williams's split-and-list algorithm for Max-2-CSP

Williams counts the optimal assignments of a Boolean constraint satisfaction problem with at most two variables per constraint in $m^{O(1)} 2^{wn/3}$ time for any $w$ above the matrix multiplication exponent, by splitting the variables in three and counting triangles; this covers MAX-2-SAT and MAX-CUT.

**Theorem (Williams, 2005).** Let $\omega$ be the exponent of matrix multiplication and let $w > \omega$ be a real number, so that two $N \times N$ integer matrices can be multiplied with $O(N^w)$ arithmetic operations. An instance of *MAX-2-CSP* consists of $n \ge 3$ Boolean variables and $m$ constraints, each a predicate on at most two of the variables; the value of an assignment is the number of constraints it satisfies. There is a deterministic algorithm that, for every integer $s$ with $0 \le s \le m$, computes the number of assignments of value exactly $s$ (in particular the maximum value and the number of assignments attaining it) in

$$
m^{O(1)}\, 2^{w n / 3}
$$

time. MAX-2-SAT and MAX-CUT on $n$-vertex graphs are special cases; with the bound $\omega < 2.376$ available when the paper appeared this gives $O(1.732^n)$ time for both.

## Expansion

Split the variables into three blocks of about $n/3$ variables each and form a tripartite graph with one vertex for each of the $3 \cdot 2^{n/3}$ partial assignments of a block. Every constraint involves at most two blocks, so each constraint can be charged to one edge between two blocks (a constraint inside a single block is charged to an edge leaving that block in a fixed way); the weight of an edge is the number of charged constraints its two partial assignments satisfy. Full assignments correspond bijectively to triangles, and the value of an assignment is the total weight of its triangle.

For each triple $(s_1, s_2, s_3)$ of weights with $s_1 + s_2 + s_3 = s$, of which there are $O(m^2)$, keep only the edges of the prescribed weights between each pair of blocks and count triangles: the number of triangles of a tripartite graph is the trace-like sum $\sum_{x,z} (AB)_{xz} C_{zx}$ of a product of two $2^{n/3} \times 2^{n/3}$ adjacency matrices, which costs $O(2^{wn/3})$. Summing over triples gives the count of assignments of value $s$.

Key unstated prerequisites needed before this node is ready for formalization:

- The matrix multiplication exponent $\omega$ as an infimum, so that for each $w > \omega$ there is an $O(N^w)$ multiplication algorithm.
- Counting triangles in a tripartite graph with parts of size $N$ by one matrix product and an inner product, in $O(N^w)$ operations.
- The split-and-list encoding: partial assignments of three blocks as vertices, assignments as triangles, values as triangle weights.
- Weight enumeration: restricting to edges of prescribed weights reduces weighted triangle counting to $O(m^2)$ unweighted counts.

## Depends on

- [Matrix multiplication exponent](../../../../TheoryOfComputation/algebraic-complexity/matrix-multiplication-exponent/matrix-multiplication-exponent.md)

## Proof depends on

- [Matrix multiplication exponent](../../../../TheoryOfComputation/algebraic-complexity/matrix-multiplication-exponent/matrix-multiplication-exponent.md)

## Sources

- R. Williams, "A new algorithm for optimal 2-constraint satisfaction and its implications", Theoretical Computer Science 348(2–3) (2005), 357–365, [https://doi.org/10.1016/j.tcs.2005.09.023](https://doi.org/10.1016/j.tcs.2005.09.023) (main result, as stated in the abstract: counting optimal solutions of MAX-2-CSP in $m^{O(1)} 2^{\omega n/3}$ time).
