# Elementary row operations and pivots preserve the solutions of a linear system

Let $A$ be a real $m \times n$ matrix with entries $a_{ij}$, let $b \in \mathbb{R}^m$, and let $E_1, \dots, E_m$ be the equations of the system $Ax = b$. An *elementary row operation* replaces one equation $E_i$ either by $\alpha E_i$ for a real $\alpha \ne 0$ or by $E_i + \beta E_k$ for some $k \ne i$ and real $\beta$; the resulting system has the same solutions as $Ax = b$. For an entry $a_{rs} \ne 0$, the *pivot on $a_{rs}$* is the sequence of elementary row operations that replaces $E_r$ by $\bar E_r = \frac{1}{a_{rs}} E_r$ and, for each $i \ne r$, replaces $E_i$ by $E_i - a_{is} \bar E_r = E_i - \frac{a_{is}}{a_{rs}} E_r$. It is the multiplication of $Ax = b$ on the left by the invertible $m \times m$ matrix $P$ that agrees with the identity matrix outside column $r$ and has the entries $P_{rr} = 1/a_{rs}$ and $P_{ir} = -a_{is}/a_{rs}$ for $i \ne r$. The resulting system $\bar A x = \bar b$, with $\bar A = PA$ and $\bar b = Pb$, has the same solutions as $Ax = b$, and its column $s$ is the $r$-th unit vector: $\bar a_{rs} = 1$ and $\bar a_{is} = 0$ for $i \ne r$.

In particular, for a linear program of maximizing $z = c_0 + c^\top x$ subject to $Ax = b$ and $x \ge 0$, with $c_0 \in \mathbb{R}$ and $c \in \mathbb{R}^n$, write the objective as the further equation $-z + c^\top x = -c_0$ in the variables $(z, x)$ and pivot on an entry $a_{rs} \ne 0$ of $A$ in this system of $m + 1$ equations. The objective row becomes $-z + \bar c^\top x = -\bar c_0$, and the linear program of maximizing $\bar c_0 + \bar c^\top x$ subject to $\bar A x = \bar b$ and $x \ge 0$ has the same feasible region as the original one and the same objective value at each feasible point.

## Remarks

The source's claims beyond the statement above. The source calls two systems with the same solution set *equivalent*. It derives the equivalence after a pivot from the fact that a pivot is a sequence of elementary row operations, and also notes that multiplying by an invertible matrix leaves $\{x : Ax = b\}$ unchanged (§2.1, pp. LP-5–LP-6). It treats the objective function as one more row of the tableau and stresses that a pivot leaves the feasible region unchanged (§2.2, pp. LP-8–LP-9).

## Proof depends on

- [Invertible row operations preserve the null space](../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/gaussian-elimination-and-row-echelon-form/ker-mul-vec-lin-mul-left-is-unit.md)

## Sources

- M. Goemans, *Linear programming*, lecture notes for 18.310 Principles of Discrete Applied Mathematics, MIT OpenCourseWare, Fall 2013 (notes dated September 2, 2013), <https://ocw.mit.edu/courses/18-310-principles-of-discrete-applied-mathematics-fall-2013/11d00f8f0f460a5e59b5e97322a218a9_MIT18_310F13_Ch8.pdf>, §2.1 "Brief Review of Some Linear Algebra", pp. LP-5–LP-6 (elementary row operations, the pivot, its matrix and the equivalence of the systems), and §2.2 "The Simplex Method on an Example", pp. LP-7–LP-9 (the objective as a row of the tableau, pivoted like the other rows).
