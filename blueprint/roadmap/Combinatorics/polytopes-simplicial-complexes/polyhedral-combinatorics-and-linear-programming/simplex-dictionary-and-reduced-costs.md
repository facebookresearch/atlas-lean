# Simplex dictionary, reduced costs, and pivot step

For a standard-form linear program with full-row-rank constraint matrix, a basis expresses the basic variables and objective in terms of the nonbasic variables, yielding reduced costs and the simplex pivot step.

Consider the standard-form linear program

$$
\max\; c^\top x \quad \text{subject to} \quad A x = b, \quad x \ge 0,
$$

where $A \in \mathbb{R}^{m \times n}$ has full row rank $m$ ($0 \le m \le n$), $b \in \mathbb{R}^m$, and $c \in \mathbb{R}^n$.

1. A **basis** is a subset $B \subseteq \{1, \dots, n\}$ of size $|B| = m$ whose column submatrix $A_B \in \mathbb{R}^{m \times m}$ is invertible; its complement $N = \{1, \dots, n\} \setminus B$ is the **nonbasis**.
2. The **basic solution** $x^B \in \mathbb{R}^n$ associated with $B$ is defined by $x^B_B = \bar{b} := A_B^{-1} b$ and $x^B_N = 0$. The basis $B$ is **feasible** when $\bar{b} \ge 0$, and **nondegenerate** when $\bar{b}_i > 0$ for every $i \in B$.
3. The **simplex dictionary** for $B$ expresses every feasible $x$ as $x_B = \bar{b} - A_B^{-1} A_N x_N$, with objective value

$$
c^\top x = c_B^\top \bar{b} + \bar{c}_N^\top x_N, \qquad \bar{c}_N = c_N - A_N^\top (A_B^\top)^{-1} c_B,
$$

where $\bar{c}_N \in \mathbb{R}^N$ is the vector of **reduced costs** (and $\bar{c}_B = 0$).

4. At a **feasible** basis $B$ ($\bar{b} \ge 0$), given an **entering index** $j \in N$ with $\bar{c}_j > 0$, let $d = A_B^{-1} A_j \in \mathbb{R}^B$ be its pivot column. If $\{ i \in B : d_i > 0 \}$ is nonempty, a **leaving index** is any $i \in B$ with $d_i > 0$ attaining the minimum ratio

$$
\theta = \min_{k \in B,\; d_k > 0} \frac{\bar{b}_k}{d_k} \ge 0,
$$

and the **pivot step** replaces $B$ by $B' = (B \setminus \{i\}) \cup \{j\}$, which remains invertible because $d_i > 0$.

## Depends on

- [Basic points of a linear system](../../../Geometry/convex-geometry/linear-programming/basic-feasible-solutions/is-basic-pt.md)

## Proof depends on

None.

## Sources

- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986 (paperback 1998), Ch. 11 (§11.1), <https://www.wiley.com/en-us/Theory+of+Linear+and+Integer+Programming-p-9780471982326>
- V. Chvátal, *Linear Programming*, W. H. Freeman, 1983, Ch. 2–3, pp. 13–38, ISBN 978-0-7167-1587-0
- D. Bertsimas and J. N. Tsitsiklis, *Introduction to Linear Optimization*, Athena Scientific, 1997, §3.2–3.3, <http://athenasc.com/linoptbook.html>
