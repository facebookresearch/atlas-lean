# MacArthur's consumer–resource variational minimization principle

This node covers R. H. MacArthur's variational minimization principle (1970) for symmetric consumer–resource ecological competition. Consider $n$ consumer species with densities $x_1, \dots, x_n \ge 0$ exploiting resources along a continuum (or discrete set of $m$ resources) with utilization kernels $a_i(r) \ge 0$, resource carrying capacity $K(r) > 0$, resource renewal rates $w(r) > 0$, and consumer mortality $m_i > 0$. Eliminating fast resource dynamics yields the symmetric Lotka–Volterra competition ODE $\dot{x}_i = x_i\bigl(b_i - \sum_{j=1}^n \alpha_{ij} x_j\bigr)$ where $\alpha_{ij} = \int w(r) a_i(r) a_j(r)\,dr$ is symmetric positive semidefinite and $b_i = \int w(r) K(r) a_i(r)\,dr - m_i$. MacArthur proved that the convex quadratic functional

$$
Q(x) = \int w(r)\,\Bigl(K(r) - \sum_{i=1}^n a_i(r) x_i\Bigr)^2 dr + 2\sum_{i=1}^n m_i x_i
$$

is a strict global Lyapunov function ($\dot{Q}(x) = -2\sum_{i=1}^n x_i\bigl(b_i - \sum_j \alpha_{ij} x_j\bigr)^2 \le 0$), so every positive trajectory converges globally to the unique (when $\alpha$ is positive definite) Karush–Kuhn–Tucker minimizer of $Q$ on $\mathbb{R}_+^n$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Derivation of the symmetric Gram-matrix competition system $\alpha_{ij} = \langle a_i, a_j \rangle_w$ from MacArthur's consumer–resource model under fast resource equilibration.
2. Computation of $\dot{Q}(x) = -2\sum_i x_i (\partial Q / \partial x_i)^2 / 4 \le 0$ showing $Q$ is a strict Lyapunov functional on $\mathbb{R}_+^n$.
3. Proof of global convergence of every interior orbit to the unique KKT minimizer of $Q$ on $\mathbb{R}_+^n$ (connecting community assembly to convex quadratic programming).

## Sources

- R. H. MacArthur, "Species packing and competitive equilibrium for many species", *Theoretical Population Biology* 1 (1970), 1–11.
- P. Chesson, "MacArthur's consumer-resource model", *Theoretical Population Biology* 37 (1990), 26–38.
