# Jump-system Lur'e model for stochastic first-order methods

Finite-sum stochastic optimization algorithms (such as SGD, SAGA, SVRG, and randomized coordinate descent) are modeled in the Hu–Seiler–Rantzer framework as a discrete-time stochastic jump linear system interconnected in feedback with the stacked component-gradient nonlinearity $\Delta = (\nabla f_1, \dots, \nabla f_m)$.

Consider the finite-sum minimization problem $\min_{x \in \mathbb{R}^d} f(x) := \frac{1}{m}\sum_{i=1}^{m} f_i(x)$ where $m \ge 1$ and each component $f_i \in \mathcal{F}_{\mu_i, L_i}(\mathbb{R}^d)$ ($0 \le \mu_i < L_i < \infty$). Let $(i_k)_{k \ge 0}$ be an i.i.d. (or finite-state Markovian) random index sequence taking values in $\{1, \dots, m\}$ with selection probabilities $p_i = \mathbb{P}(i_k = i) > 0$, $\sum_{i=1}^m p_i = 1$. A **jump-system Lur'e realization** consists of mode-dependent matrices $(A_i, B_i, C_i, D_i)_{i=1}^{m}$ such that

$$
\xi_{k+1} = (A_{i_k} \otimes I_d)\,\xi_k + (B_{i_k} \otimes I_d)\,u_k, \qquad y_k = (C_{i_k} \otimes I_d)\,\xi_k, \qquad u_k = \nabla f_{i_k}(y_k) \qquad (k \ge 0)
$$

(or with stacked feedback $u_k = (\nabla f_1(y_k^{(1)}), \dots, \nabla f_m(y_k^{(m)}))$ for table-based variance-reduced methods). For stochastic gradient descent with constant step $\alpha$, the single-oracle form has $A_i = 1$, $B_i = -\alpha$, and $C_i = 1$ (equivalently $B_i = -\alpha e_i^\top$ in the stacked-gradient form). For SAGA, the mode $i_k$ refreshes the $i_k$-th slot of a stored table of $m$ past component gradients while leaving the other slots unchanged; for SVRG, an inner loop uses a stored full-gradient snapshot that is periodically refreshed. In both variance-reduced schemes, the augmented equilibrium state $\xi_\star$ satisfies $\xi_{k+1} = \xi_\star$ identically whenever $\xi_k = \xi_\star$.

## Depends on

- [Lur'e feedback formulation of iterative optimization algorithms](lure-feedback-formulation-of-iterative-algorithms.md)
- [Convergence of stochastic gradient descent](../../gradient-descent/integral-sgd-average-sub-le.md)

## Proof depends on

- [Lur'e feedback formulation of iterative optimization algorithms](lure-feedback-formulation-of-iterative-algorithms.md)

## Sources

- B. Hu, P. Seiler, and A. Rantzer, "A unified analysis of stochastic optimization methods using jump system theory and quadratic constraints," *Proceedings of the 30th Conference on Learning Theory (COLT 2017)*, PMLR 65:1157–1189, 2017, Section 2, [PMLR v65](https://proceedings.mlr.press/v65/hu17a.html).
