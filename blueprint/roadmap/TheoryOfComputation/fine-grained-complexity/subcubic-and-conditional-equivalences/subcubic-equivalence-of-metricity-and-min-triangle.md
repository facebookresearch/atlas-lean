# Subcubic equivalence of Metricity and Minimum-Weight Triangle with APSP

Checking whether an $n \times n$ symmetric nonnegative matrix satisfies the triangle inequality (Metricity) and computing a minimum-weight triangle are both subcubically equivalent to APSP under fine-grained reductions.

## Statement

For $n \times n$ matrices with integer entries bounded by $M = \mathrm{poly}(n)$ in the word-RAM model, both of the following problems are subcubically equivalent to APSP:

1. *Metricity*: given a symmetric $n \times n$ matrix $D$ with $D_{i, i} = 0$ and $D_{i, j} \ge 0$, decide whether $D_{i, j} \le D_{i, k} + D_{k, j}$ for all $i, j, k \in [n]$;
2. *Minimum-Weight Triangle*: compute $\min_{i, j, k} (W_{i, j} + W_{j, k} + W_{k, i})$.

## Proof

Metricity reduces directly to Min-Plus Product by verifying whether $(D \star D)_{i, j} = D_{i, j}$ for all $i, j$. Conversely, given a tripartite Negative-Weight Triangle instance on vertex parts $A, B, C$ (each of size $k$) with edge weights $w(u, v) \in [-M, M]$, set $L = 4 M$ and define the $3k \times 3k$ symmetric nonnegative matrix $D$ with $D(u, u) = 0$ by:

$$
D(u, v) = \begin{cases} L & u \ne v \text{ in the same part}, \\ L + w(u, v) & \{u, v\} \in (A \times B) \cup (B \times C), \\ 2 L - w(u, v) & \{u, v\} \in A \times C. \end{cases}
$$

Every triple not spanning all three parts satisfies the triangle inequality automatically because $L + (L + w) \ge 7M > 5M \ge L + w'$ and $L + (2L - w) \ge 11M > 9M \ge 2L - w'$. For any tripartite triple $a \in A, b \in B, c \in C$, the two orientations bounding $D(a, b)$ and $D(b, c)$ hold automatically since $(L + w_1) + (2L - w_2) \ge 10M > 5M$, leaving only $D(a, c) > D(a, b) + D(b, c)$, which holds if and only if $2L - w(a, c) > 2L + w(a, b) + w(b, c)$, i.e. $w(a, b) + w(b, c) + w(a, c) < 0$. Thus $D$ fails Metricity if and only if the tripartite graph contains a negative-weight triangle. Minimum-Weight Triangle reduces to Negative-Weight Triangle by binary search over $O(\log M)$ shifts.

## Depends on

- [Subcubic equivalence of APSP, Min-Plus Product, and Negative Triangle](subcubic-equivalence-of-apsp-and-negative-triangle.md)

## Proof depends on

- [Subcubic equivalence of APSP, Min-Plus Product, and Negative Triangle](subcubic-equivalence-of-apsp-and-negative-triangle.md)

## Sources

- V. Vassilevska Williams and R. Williams, "Subcubic equivalences between path, matrix, and triangle problems", *Journal of the ACM* 65(5):27:1–27:38, 2018, Section 4, [https://doi.org/10.1145/3186893](https://doi.org/10.1145/3186893).
