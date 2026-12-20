# Controlled Cucker–Smale system with sparse $\ell^1$ control budget

Caponigro–Fornasier–Piccoli–Trélat add to each agent of a Cucker–Smale system an external control $u_i$ under the budget $\sum_i \|u_i(t)\| \le M$, and define feedback sets $U(x, v)$ by an $\ell^1$-penalized variational principle whose values are sparse, with at most one active agent, outside a null set of states.

Let $N \ge 2$, $d \ge 1$, $M > 0$, and let $a \in C^1([0, +\infty))$ be a positive nonincreasing function; $\|\cdot\|$ is the Euclidean norm of $\mathbb{R}^d$. **Admissible controls** are measurable functions $u = (u_1, \dots, u_N) : [0, +\infty) \to (\mathbb{R}^d)^N$ satisfying

$$
\sum_{i=1}^N \|u_i(t)\| \le M \qquad \text{for every } t \ge 0, \tag{8}
$$

and the **controlled Cucker–Smale system** is

$$
\dot{x}_i(t) = v_i(t), \qquad \dot{v}_i(t) = \frac{1}{N} \sum_{j=1}^N a\bigl(\|x_j(t) - x_i(t)\|\bigr)\bigl(v_j(t) - v_i(t)\bigr) + u_i(t) \qquad (1 \le i \le N), \tag{9}
$$

with $x_i, v_i \in \mathbb{R}^d$; in matrix form $\dot{x} = v$, $\dot{v} = -L_x v + u$, where $L_x$ is the Laplacian of the matrix $(a(\|x_j - x_i\|)/N)_{i,j=1}^N$.

For $v \in (\mathbb{R}^d)^N$ write $\bar{v} = \frac{1}{N} \sum_{i=1}^N v_i$ and $v_{\perp i} = v_i - \bar{v}$, and let $B(u, v) = \frac{1}{2N^2} \sum_{i,j=1}^N \langle u_i - u_j, v_i - v_j \rangle$. Set

$$
\gamma(X) = \int_{\sqrt{X}}^\infty a\bigl(\sqrt{2N}\, r\bigr)\, dr. \tag{12}
$$

**Definition 4 (feedback sets).** For $(x, v) \in (\mathbb{R}^d)^N \times (\mathbb{R}^d)^N$, $U(x, v)$ is the set of solutions of

$$
\min\; B(v, u) + \gamma\bigl(B(x, x)\bigr) \frac{1}{N} \sum_{i=1}^N \|u_i\| \qquad \text{subject to} \qquad \sum_{i=1}^N \|u_i\| \le M. \tag{11}
$$

**Structure of $U(x, v)$ (Remark 3).** Every $u \in U(x, v)$ has the form $u_i = 0$ if $v_{\perp i} = 0$ and $u_i = -\alpha_i v_{\perp i} / \|v_{\perp i}\|$ if $v_{\perp i} \ne 0$, with $\alpha_i \ge 0$ and $0 \le \sum_i \alpha_i \le M$. The state space splits into the disjoint sets

- $C_1$: $\max_i \|v_{\perp i}\| < \gamma(B(x, x))$;
- $C_2$: $\max_i \|v_{\perp i}\| = \gamma(B(x, x))$;
- $C_3$: $\max_i \|v_{\perp i}\| > \gamma(B(x, x))$ and a unique $i$ has $\|v_{\perp i}\| > \|v_{\perp j}\|$ for every $j \ne i$;
- $C_4$: $\max_i \|v_{\perp i}\| > \gamma(B(x, x))$ and there are $k \ge 2$ indices $i_1, \dots, i_k$ with $\|v_{\perp i_1}\| = \dots = \|v_{\perp i_k}\|$ and $\|v_{\perp i_1}\| > \|v_{\perp j}\|$ for every $j \notin \{i_1, \dots, i_k\}$.

$C_1$ and $C_3$ are open and the complement of $C_1 \cup C_3$ has Lebesgue measure zero. On $C_1 \cup C_3$ the set $U(x, v)$ is a single vector with at most one nonzero component: $U = \{0\}$ on $C_1$, and on $C_3$ it is $(0, \dots, 0, -M v_{\perp i} / \|v_{\perp i}\|, 0, \dots, 0)$ for the unique maximizing $i$. On $C_2 \cup C_4$ a control in $U(x, v)$ may not be sparse: $U(x, v)$ consists of all $u$ with $u_i = -\alpha_i v_{\perp i} / \|v_{\perp i}\|$, $\alpha_i \ge 0$, where $0 \le \sum_i \alpha_i \le M$ on $C_2$ and $\sum_i \alpha_i = M$ on $C_4$.

**Definition 5 (componentwise sparse feedback).** The selection $u^\circ = u^\circ(x, v) \in U(x, v)$ is: $u^\circ = 0$ if $\max_{1 \le i \le N} \|v_{\perp i}\| \le \gamma(B(x, x))$; otherwise, with $j$ the smallest index such that $\|v_{\perp j}\| = \max_{1 \le i \le N} \|v_{\perp i}\|$, $u_j^\circ = -M v_{\perp j} / \|v_{\perp j}\|$ and $u_i^\circ = 0$ for every $i \ne j$.

## Depends on

- [Cucker–Smale flocking model](../../../../Dynamics/smooth-dynamics/synchronization-and-collective-motion/cucker-smale-flocking-model.md): the uncontrolled system, here with weight $a(\cdot)/N$ and no coupling constant.

## Proof depends on

None.

## Sources

- [M. Caponigro, M. Fornasier, B. Piccoli, and E. Trélat, Sparse stabilization and control of alignment models, *Math. Models Methods Appl. Sci.* 25 (2015), 521–564](https://doi.org/10.1142/S0218202515400059), Section 1.2, equations (2), (8)–(10); Section 2.2, Definition 4, equations (11)–(12), Remark 3 and Definition 5.
