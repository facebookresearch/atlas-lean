# Threshold majority dynamics on symmetric weighted graphs

Given a finite symmetric real weight matrix $W = (w_{ij}) \in \mathbb{R}^{n \times n}$ ($n \ge 1$) and threshold vector $\theta \in \mathbb{R}^n$, **binary threshold (majority) dynamics** evolves spin profiles $s(t) \in \{-1, +1\}^n$ by setting each updated vertex to $+1$ if its local field $\sum_j w_{ij} s_j - \theta_i \ge 0$ and $-1$ otherwise.

## Definition

Fix an integer $n \ge 1$, a real symmetric matrix $W = (w_{ij}) \in \mathbb{R}^{n \times n}$ ($w_{ij} = w_{ji}$), and a threshold vector $\theta = (\theta_1, \dots, \theta_n) \in \mathbb{R}^n$. For any spin configuration $s \in \{-1, +1\}^n$ and vertex $i \in \{1, \dots, n\}$, define the **local field**

$$
h_i(s) = \sum_{j=1}^n w_{ij} s_j - \theta_i,
$$

and the threshold sign function $\sigma : \mathbb{R} \to \{-1, +1\}$ with $\sigma(u) = +1$ for $u \ge 0$ and $\sigma(u) = -1$ for $u < 0$.

1. (**Synchronous majority dynamics.**) All vertices update simultaneously at each step $t \in \mathbb{Z}_{\ge 0}$:

    $$
    s_i(t + 1) = \sigma\bigl(h_i(s(t))\bigr) \qquad (1 \le i \le n).
    $$

2. (**Asynchronous single-vertex dynamics.**) At step $t$, a single vertex $i_t \in \{1, \dots, n\}$ updates via $s_{i_t}(t + 1) = \sigma(h_{i_t}(s(t)))$ while $s_j(t + 1) = s_j(t)$ for all $j \ne i_t$. A schedule $(i_t)_{t \ge 0}$ is **fair** if every vertex appears infinitely often.

When $W$ is the adjacency matrix of an undirected graph and $\theta = 0$, this is the **simple majority rule** (with ties broken to $+1$). A configuration $s^*$ is a **fixed point** if $s_i^* = \sigma(h_i(s^*))$ for all $i$.

## Depends on

None. The finite-state discrete dynamical system is specified directly on $\{-1, +1\}^n$.

## Proof depends on

None.

## Sources

- E. Goles and J. Olivos, ["Periodic behaviour of generalized threshold functions"](https://doi.org/10.1016/0012-365X(80)90121-1), *Discrete Mathematics* 30 (1980), no. 2, 187–189, Section 1.
- E. Goles and S. Martínez, [*Neural and Automata Networks: Dynamical Behavior and Applications*](https://doi.org/10.1007/978-94-009-0529-0), Kluwer / Springer, 1990, Chapter 1, Section 1.5.
