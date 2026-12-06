# Fixed-point convergence of asynchronous majority dynamics

For asynchronous single-vertex threshold majority updates on $\{-1, +1\}^n$ with real symmetric weight matrix $W = W^\top$, nonnegative diagonal entries $w_{ii} \ge 0$, and thresholds $\theta \in \mathbb{R}^n$, every fair schedule terminates in finitely many steps at a fixed point.

## Statement

Let $n \ge 1$, let $W = (w_{ij}) \in \mathbb{R}^{n \times n}$ be symmetric ($w_{ij} = w_{ji}$) with **nonnegative self-weights** $w_{ii} \ge 0$ for all $i \in \{1, \dots, n\}$, and let $\theta \in \mathbb{R}^n$. Consider asynchronous single-vertex updates $s_{i_t}(t + 1) = \sigma(h_{i_t}(s(t)))$ along any fair schedule $(i_t)_{t \ge 0}$. Then for every initial state $s(0) \in \{-1, +1\}^n$, there exists a finite step $T \in \mathbb{Z}_{\ge 0}$ such that $s(t) = s(T)$ for all $t \ge T$, and $s(T)$ is a fixed point of the threshold dynamics.

The nonnegativity condition $w_{ii} \ge 0$ is sharp: for $n = 1$, $w_{11} = -1$, and $\theta_1 = 0$, the single vertex alternates $+1 \to -1 \to +1$ forever.

## Proof idea

As in the synchronous case, choose $\delta > 0$ strictly smaller than $\min\{-h_i(s) : h_i(s) < 0\}$ over all $i$ and $s \in \{-1, +1\}^n$ (or any $\delta > 0$ if no strictly negative value occurs) and set $\tilde{\theta}_i = \theta_i - \delta$ so that $\tilde{h}_i(s) = h_i(s) + \delta \ne 0$ everywhere without altering any update. Define the quadratic Hopfield–Lyapunov energy

$$
H(s) = -\frac{1}{2} \sum_{i,j=1}^n w_{ij} s_i s_j + \sum_{i=1}^n \tilde{\theta}_i s_i \qquad \bigl(s \in \{-1, +1\}^n\bigr).
$$

If vertex $i$ flips from $s_i$ to $s_i' = -s_i$ while all other coordinates remain fixed, symmetry $w_{ij} = w_{ji}$ and $(s_i')^2 = s_i^2 = 1$ give

$$
H(s') - H(s) = -(s_i' - s_i)\!\left(\sum_{j \ne i} w_{ij} s_j - \tilde{\theta}_i\right) = -(s_i' - s_i)\, \tilde{h}_i(s) - 2 w_{ii}.
$$

Because $s_i' - s_i = 2 s_i'$ has the same sign as $\tilde{h}_i(s) \ne 0$ and $w_{ii} \ge 0$, every flip strictly decreases $H$ by $2|\tilde{h}_i(s)| + 2w_{ii} > 0$. Since $\{-1, +1\}^n$ is finite, only finitely many flips can occur, and fairness of the schedule ensures that the resulting constant state $s(T)$ satisfies $s_i(T) = \sigma(h_i(s(T)))$ for every $i$.

## Depends on

- [Threshold majority dynamics on symmetric weighted graphs](threshold-majority-dynamics-on-weighted-graphs.md)

## Proof depends on

- [Threshold majority dynamics on symmetric weighted graphs](threshold-majority-dynamics-on-weighted-graphs.md)

## Sources

- J. J. Hopfield, ["Neural networks and physical systems with emergent collective computational abilities"](https://doi.org/10.1073/pnas.79.8.2554), *Proceedings of the National Academy of Sciences* 79 (1982), no. 8, 2554–2558, Equation (7).
- E. Goles and S. Martínez, [*Neural and Automata Networks: Dynamical Behavior and Applications*](https://doi.org/10.1007/978-94-009-0529-0), Kluwer / Springer, 1990, Chapter 3, Section 3.3 (Lyapunov functionals for sequential iteration).
