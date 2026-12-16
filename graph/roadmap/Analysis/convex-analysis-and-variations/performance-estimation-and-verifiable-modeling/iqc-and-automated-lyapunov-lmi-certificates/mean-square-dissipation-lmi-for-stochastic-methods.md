# Mean-square dissipation LMI for stochastic optimization methods

If a jump-system Lur'e model of a stochastic first-order method satisfies an expected-value dissipation LMI with $P \succ 0$ and $\rho \in (0, 1)$, it achieves mean-square linear convergence $\mathbb{E}[\|\xi_k - \xi_\star\|^2] \le \kappa(P)\,\rho^{2k}\|\xi_0 - \xi_\star\|^2$ (or linear convergence to a bounded noise ball under nonzero variance).

Let $(A_i, B_i, C_i)_{i=1}^{m}$ be an i.i.d. jump-system Lur'e model with mode probabilities $p_i > 0$ ($\sum_{i=1}^m p_i = 1$) interconnected with component gradients $\Delta_i = \nabla f_i$ ($f_i \in \mathcal{F}_{\mu_i, L_i}(\mathbb{R}^d)$) satisfying the componentwise quadratic constraints $(\tilde{y}_k, \tilde{u}_k)^\top (M_i \otimes I_d)(\tilde{y}_k, \tilde{u}_k) \ge 0$ (around the minimizer $x_\star$ of $f = \frac{1}{m}\sum_{i=1}^m f_i$, with variance residual $\sigma_\star^2 := \frac{1}{m}\sum_{i=1}^m \|\nabla f_i(x_\star)\|^2$). Suppose $P \in \mathbb{S}^n$ with $P \succ 0$, $\rho \in (0, 1)$, and multipliers $\lambda_1, \dots, \lambda_m \ge 0$ satisfy the **mean-square dissipation LMI**

$$
\sum_{i=1}^{m} p_i \begin{pmatrix} A_i^\top P A_i - \rho^2 P & A_i^\top P B_i \\ B_i^\top P A_i & B_i^\top P B_i \end{pmatrix} + \sum_{i=1}^{m} \lambda_i \begin{pmatrix} C_i^\top & 0 \\ 0 & I \end{pmatrix} M_i \begin{pmatrix} C_i & 0 \\ 0 & I \end{pmatrix} \preceq 0.
$$

**Exact-equilibrium case (e.g., SAGA and SVRG for arbitrary $\sigma_\star \ge 0$, or interpolated SGD with $\sigma_\star^2 = 0$):** When the augmented jump system satisfies $\xi_{k+1} = \xi_\star$ almost surely at $\xi_k = \xi_\star$, taking conditional expectation given $\xi_k$ gives $\mathbb{E}[\tilde{\xi}_{k+1}^\top(P \otimes I_d)\tilde{\xi}_{k+1} \mid \xi_k] \le \rho^2 \tilde{\xi}_k^\top(P \otimes I_d)\tilde{\xi}_k$, whence

$$
\mathbb{E}\bigl[\|\xi_k - \xi_\star\|^2\bigr] \le \frac{\lambda_{\max}(P)}{\lambda_{\min}(P)}\,\rho^{2k}\|\xi_0 - \xi_\star\|^2 \qquad \forall k \ge 0.
$$

**Nonzero-variance non-exact-equilibrium case (e.g., constant-step SGD with $\sigma_\star^2 > 0$):** Augmenting the LMI with an additive disturbance channel $w_k = \nabla f_{i_k}(x_\star)$ yields $\mathbb{E}[\tilde{\xi}_{k+1}^\top(P \otimes I_d)\tilde{\xi}_{k+1}] \le \rho^2 \mathbb{E}[\tilde{\xi}_k^\top(P \otimes I_d)\tilde{\xi}_k] + c_w \sigma_\star^2$, certifying linear convergence to the neighborhood $\frac{c_w \sigma_\star^2}{(1 - \rho^2)\lambda_{\min}(P)}$.

## Depends on

- [Jump-system Lur'e model for stochastic first-order methods](jump-system-iqc-model-for-stochastic-optimization.md)
- [Dissipation LMI certifying linear convergence via hard IQCs](iqc-dissipation-inequality-lmi-for-exponential-convergence.md)
- [Pointwise sector IQC for smooth strongly convex gradients](sector-iqc-for-strongly-convex-smooth-gradients.md)

## Proof depends on

- [Jump-system Lur'e model for stochastic first-order methods](jump-system-iqc-model-for-stochastic-optimization.md)
- [Dissipation LMI certifying linear convergence via hard IQCs](iqc-dissipation-inequality-lmi-for-exponential-convergence.md)

## Sources

- B. Hu, P. Seiler, and A. Rantzer, "A unified analysis of stochastic optimization methods using jump system theory and quadratic constraints," *Proceedings of the 30th Conference on Learning Theory (COLT 2017)*, PMLR 65:1157–1189, 2017, Theorem 3 and Theorem 5, [PMLR v65](https://proceedings.mlr.press/v65/hu17a.html).
