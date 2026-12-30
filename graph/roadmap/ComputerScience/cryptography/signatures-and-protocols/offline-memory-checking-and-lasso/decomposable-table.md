# Decomposable lookup tables

Let $F$ be a field and let $c, k, C, D, m \in \mathbb{N}$
with $c \ge 1$. Let $\mathbf{T}$ be a table of size $N = 2^{cm}$ with entries in $F$, each index
written as $c$ chunks $r = (r_1, \dots, r_c)$ with $r_i \in \{0,1\}^m$, so that
$\log_2 N = cm$ and each chunk has $\log_2 N / c = m$ bits. Then $\mathbf{T}$ is
$c$-decomposable with $k$ subtables and cost constants $C$ and $D$ when there are tables
$T_1, \dots, T_k$ indexed by $\{0,1\}^m$, so each of size $2^m = N^{1/c}$, chunk assignments
$i_1, \dots, i_k \in \{1, \dots, c\}$ and a polynomial $g \in F[y_1, \dots, y_k]$ of degree at
most $1$ in each variable and of total degree at most $k$ such that

$$\mathbf{T}[r] = g\bigl(T_1[r_{i_1}], \dots, T_k[r_{i_k}]\bigr)$$

for every index $r$, and, for each $j$, some arithmetic circuit over $F$ with inputs
$x_1, \dots, x_m$, one output and at most $C \log_2 N + D = Ccm + D$ gates evaluates at every
$x \in F^m$ to the multilinear extension
$\widetilde{T_j}(x) = \sum_{a \in \{0,1\}^m} T_j[a] \prod_{i=1}^{m} \ell_{a_i}(x_i)$, where
$\ell_1(t) = t$ and $\ell_0(t) = 1 - t$.

The requirement that each subtable's multilinear extension be evaluable in $O(\log N)$ time is
read for one table as this circuit bound, with the constants $C$ and $D$ given in advance as
parameters of the definition (this definition's convention). Circuit size counts additions,
subtractions and multiplications; constants and input access are free, and a circuit may depend
on its subtable but not on the evaluation point. Requiring one pair $C, D$ for every $m$ gives
$c$-decomposability of a family of tables $(\mathbf{T}_m)_{m \in \mathbb{N}}$ (derived here).
For $m = 0$ ($N = 1$) the bound is $D$; for $k = 0$, $g$ is a constant, so $\mathbf{T}$ is
constant; $c = 0$ is excluded.

## Sources

- [S. Setty, J. Thaler and R. Wahby, *Unlocking the Lookup Singularity with Lasso*, EUROCRYPT 2024, LNCS 14656 (not read; unverified)](<https://doi.org/10.1007/978-3-031-58751-1_7>), and its version IACR ePrint 2023/1216 (not read; unverified); A. Arun, S. Setty and J. Thaler, *Jolt: SNARKs for Virtual Machines via Lookups*, EUROCRYPT 2024, and its version IACR ePrint 2023/1217 (not read; unverified).
