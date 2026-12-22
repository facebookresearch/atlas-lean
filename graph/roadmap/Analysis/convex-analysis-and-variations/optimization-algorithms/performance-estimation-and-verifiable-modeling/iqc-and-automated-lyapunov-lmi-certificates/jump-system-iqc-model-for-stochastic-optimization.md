# Jump-system Lur'e model for stochastic first-order methods

Finite-sum stochastic optimization algorithms (such as SAGA, SAG, Finito, and SDCA) are modeled in the Hu–Seiler–Rantzer framework as a discrete-time stochastic jump linear system interconnected in feedback with the stacked component-gradient nonlinearity $\Delta = (\nabla f_1, \dots, \nabla f_m)$.

Consider the finite-sum minimization problem $\min_{x \in \mathbb{R}^d} f(x) := \frac{1}{m}\sum_{i=1}^{m} f_i(x)$ where $m \ge 1$ and each component $f_i \in \mathcal{F}_{\mu_i, L_i}(\mathbb{R}^d)$ ($0 \le \mu_i < L_i < \infty$). Let $(i_k)_{k \ge 0}$ be an i.i.d. (or finite-state Markovian) random index sequence taking values in $\{1, \dots, m\}$ with selection probabilities $p_i = \mathbb{P}(i_k = i) > 0$, $\sum_{i=1}^m p_i = 1$. A **jump-system Lur'e realization** with state dimension $n \ge 1$ consists of mode-dependent matrices $A_i \in \mathbb{R}^{n \times n}$ and $B_i \in \mathbb{R}^{n \times m}$ ($i = 1, \dots, m$) and one output matrix $C \in \mathbb{R}^{1 \times n}$ such that the states $\xi_k \in \mathbb{R}^{nd}$ satisfy

$$
\xi_{k+1} = (A_{i_k} \otimes I_d)\,\xi_k + (B_{i_k} \otimes I_d)\,u_k, \qquad y_k = (C \otimes I_d)\,\xi_k, \qquad u_k = (\nabla f_1(y_k), \dots, \nabla f_m(y_k)) \qquad (k \ge 0).
$$

The input $u_k$ stacks all $m$ component gradients at the one point $y_k$ and is the same in every mode; only $A_i$ and $B_i$ depend on the mode. For stochastic gradient descent with constant step $\alpha$, the model has $A_i = 1$, $B_i = -\alpha e_i^\top$ (with $e_i \in \mathbb{R}^m$ the $i$-th unit vector), and $C = 1$. For SAGA, the mode $i_k$ refreshes the $i_k$-th slot of a stored table of $m$ past component gradients while leaving the other slots unchanged. When $f$ has a unique point $x_\star$ with $\nabla f(x_\star) = 0$, an **equilibrium state** for $x_\star$ is a state $\xi_\star$ with $(C \otimes I_d)\,\xi_\star = x_\star$ and $\xi_\star = (A_i \otimes I_d)\,\xi_\star + (B_i \otimes I_d)\,u_\star$ for every $i$, where $u_\star := (\nabla f_1(x_\star), \dots, \nabla f_m(x_\star))$; then $\xi_{k+1} = \xi_\star$ whenever $\xi_k = \xi_\star$.

## Remarks

The source's claims beyond the statement above.

- Hu, Seiler and Rantzer write SAGA, SAG, Finito and SDCA in this form and tabulate the matrices $A_i$, $B_i$ and $C$ of each method (Section 3, Table 1); SDCA is taken in its version without duality, for an objective with an added $\ell_2$ term (Section 3, equation (12)).
- The article notes that forming $u_k$ takes every component gradient, while the sparsity of $B_{i_k}$ lets the product $(B_{i_k} \otimes I_d)\,u_k$ use a single one, which is how the model reflects the low cost of a step (Section 3).
- The article states that its model (6), in which the index is drawn independently at every step from one fixed distribution (Section 2.2), does not represent SVRG, and gives as the reason that part of that method is deterministic and periodic (Section 6).

## Depends on

- [Lur'e feedback formulation of iterative optimization algorithms](lure-feedback-formulation-of-iterative-algorithms.md)
- [Convergence of stochastic gradient descent](../../gradient-descent/integral-sgd-average-sub-le.md)

## Proof depends on

- [Lur'e feedback formulation of iterative optimization algorithms](lure-feedback-formulation-of-iterative-algorithms.md)

## Sources

- B. Hu, P. Seiler, and A. Rantzer, "A unified analysis of stochastic optimization methods using jump system theory and quadratic constraints," *Proceedings of the 30th Conference on Learning Theory (COLT 2017)*, PMLR 65:1157–1189, 2017, Section 2.2 (linear jump systems), Section 3 (model (6), Table 1, equilibrium (18)) and Section 6, [PMLR v65](https://proceedings.mlr.press/v65/hu17b.html).
