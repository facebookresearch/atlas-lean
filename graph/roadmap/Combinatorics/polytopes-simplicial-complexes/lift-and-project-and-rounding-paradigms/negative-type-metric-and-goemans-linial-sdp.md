# Negative-type metrics and the Goemans–Linial SDP relaxation

A negative-type ($\ell_2^2$) semimetric assigns Euclidean vectors to vertices whose squared Euclidean distances satisfy the triangle inequality, forming the feasible region of the Goemans–Linial semidefinite relaxation of uniform sparsest cut.

Let $V$ be a finite set of size $n \ge 2$.

1. A semimetric $d : V \times V \to \mathbb{R}_{\ge 0}$ is of **negative type** (an **$\ell_2^2$ semimetric**) if there exist an integer $k \ge 1$ and vectors $v_i \in \mathbb{R}^k$ ($i \in V$) such that $d(i, j) = \|v_i - v_j\|_2^2$ for all $i, j \in V$ and the **$\ell_2^2$ triangle inequality** holds for all triples $i, j, \ell \in V$:

$$
\|v_i - v_\ell\|_2^2 \le \|v_i - v_j\|_2^2 + \|v_j - v_\ell\|_2^2.
$$

Equivalently, the Gram matrix $X_{ij} = \langle v_i, v_j \rangle$ is positive semidefinite ($X \succeq 0$) and satisfies the linear inequality $X_{i\ell} + X_{jj} \ge X_{ij} + X_{j\ell}$ for all $i, j, \ell \in V$.

2. Given an undirected graph $G = (V, E)$ with nonnegative edge capacities $c : E \to \mathbb{R}_{\ge 0}$, the **Goemans–Linial SDP relaxation** of uniform sparsest cut is

$$
\mathrm{SDP}(G) = \inf \left\{ \sum_{\{i, j\} \in E} c_{ij} \|v_i - v_j\|_2^2 : (v_i)_{i \in V} \text{ is an } \ell_2^2 \text{ semimetric},\; \sum_{\{i, j\} \subseteq V} \|v_i - v_j\|_2^2 = 1 \right\}.
$$

The **uniform sparsest cut optimum** of $(G, c)$ is $\phi^*(G) = \min_{0 < |S| < n} c(\delta(S)) / (|S|\,|V \setminus S|)$.

In Lean, this relaxation is the [Goemans–Linial relaxation value](../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/graph-partitioning-and-balanced-cuts/gl-value.md) over [feasible Goemans–Linial solutions](../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/graph-partitioning-and-balanced-cuts/feasible.md).

## Depends on

- [Feasible matrices of the MAX CUT semidefinite program](../../../ComputerScience/algorithm-design-and-optimization/approximation-algorithms/goemans-williamson-max-cut-algorithm/sdpfeasible.md)

## Proof depends on

None.

## Sources

- S. Arora, S. Rao, and U. Vazirani, "Expander flows, geometric embeddings and graph partitioning", *Journal of the ACM* 56(2) (2009), Article 5, §2, <https://doi.org/10.1145/1502793.1502794>
- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, Ch. 15 (§15.4), <https://doi.org/10.1017/CBO9780511921735>
