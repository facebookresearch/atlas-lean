# Mean-square dissipation LMI for stochastic optimization methods

If a jump-system Lur'e model of a stochastic first-order method satisfies an expected-value dissipation LMI with $P \succ 0$ and $\rho \in (0, 1)$, it achieves mean-square linear convergence $\mathbb{E}[\|\xi_k - \xi_\star\|^2] \le \kappa(P)\,\rho^{2k}\|\xi_0 - \xi_\star\|^2$.

Let $(A_i, B_i)_{i=1}^{m}$ and $C$ be a jump-system Lur'e model with state dimension $n$ (so $A_i \in \mathbb{R}^{n \times n}$, $B_i \in \mathbb{R}^{n \times m}$, $C \in \mathbb{R}^{1 \times n}$ and $\xi_k \in \mathbb{R}^{nd}$), with output $y_k = (C \otimes I_d)\,\xi_k$ and stacked input $u_k = (\nabla f_1(y_k), \dots, \nabla f_m(y_k))$, whose index $i_k$ is drawn independently and uniformly, $\mathbb{P}(i_k = i) = \frac{1}{m}$. Suppose there is a unique $x_\star \in \mathbb{R}^d$ at which the gradient of the objective vanishes, and let $\xi_\star$ be an equilibrium state of the model for $x_\star$. Write $\bar{u}(x) := \frac{1}{m}\sum_{i=1}^{m} \nabla f_i(x)$, and suppose that for a constant $L$ and prescribed scalars $\nu$ and $\gamma$ the two quadratic constraints

$$
\begin{pmatrix} x - x_\star \\ \bar{u}(x) - \bar{u}(x_\star) \end{pmatrix}^{\!\top} \begin{pmatrix} 2L\nu I_d & (L - \nu) I_d \\ (L - \nu) I_d & -2 I_d \end{pmatrix} \begin{pmatrix} x - x_\star \\ \bar{u}(x) - \bar{u}(x_\star) \end{pmatrix} \ge 0
$$

$$
\begin{pmatrix} x - x_\star \\ \nabla f_i(x) - \nabla f_i(x_\star) \end{pmatrix}^{\!\top} \begin{pmatrix} 2L\gamma I_d & (L - \gamma) I_d \\ (L - \gamma) I_d & -2 I_d \end{pmatrix} \begin{pmatrix} x - x_\star \\ \nabla f_i(x) - \nabla f_i(x_\star) \end{pmatrix} \ge 0 \qquad (i = 1, \dots, m)
$$

hold for every $x \in \mathbb{R}^d$. Let $e \in \mathbb{R}^m$ be the vector of ones and $e_i \in \mathbb{R}^m$ the $i$-th unit vector, and set

$$
D_{\psi 1} = \begin{pmatrix} L & \nu & L & \gamma & \cdots & L & \gamma \end{pmatrix}^{\!\top} \in \mathbb{R}^{2m+2}, \qquad D_{\psi 2} = \begin{pmatrix} -\tfrac{1}{m} e & \tfrac{1}{m} e & -e_1 & e_1 & \cdots & -e_m & e_m \end{pmatrix}^{\!\top} \in \mathbb{R}^{(2m+2) \times m}.
$$

Suppose a real symmetric $n \times n$ matrix $P \succ 0$, a number $\rho \in (0, 1)$ and multipliers $\lambda_1, \lambda_2 \ge 0$ satisfy the **mean-square dissipation LMI**

$$
\frac{1}{m}\sum_{i=1}^{m} \begin{pmatrix} A_i^\top P A_i - \rho^2 P & A_i^\top P B_i \\ B_i^\top P A_i & B_i^\top P B_i \end{pmatrix} + \begin{pmatrix} C^\top D_{\psi 1}^\top \\ D_{\psi 2}^\top \end{pmatrix} \left( \begin{pmatrix} \lambda_1 & 0 \\ 0 & \tfrac{\lambda_2}{m} I_m \end{pmatrix} \otimes \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \right) \begin{pmatrix} D_{\psi 1} C & D_{\psi 2} \end{pmatrix} \preceq 0.
$$

Then, with $\tilde{\xi}_k := \xi_k - \xi_\star$, every $k \ge 1$ and every initial state $\xi_0$ satisfy $\mathbb{E}[\tilde{\xi}_{k+1}^\top(P \otimes I_d)\tilde{\xi}_{k+1}] \le \rho^2\,\mathbb{E}[\tilde{\xi}_k^\top(P \otimes I_d)\tilde{\xi}_k]$ and

$$
\mathbb{E}\bigl[\|\xi_k - \xi_\star\|^2\bigr] \le \frac{\lambda_{\max}(P)}{\lambda_{\min}(P)}\,\rho^{2k}\|\xi_0 - \xi_\star\|^2 \qquad \forall k \ge 1.
$$

## Depends on

- [Jump-system Lur'e model for stochastic first-order methods](jump-system-iqc-model-for-stochastic-optimization.md)
- [Dissipation LMI certifying linear convergence via hard IQCs](iqc-dissipation-inequality-lmi-for-exponential-convergence.md)
- [Pointwise sector IQC for smooth strongly convex gradients](sector-iqc-for-strongly-convex-smooth-gradients.md)

## Proof depends on

- [Jump-system Lur'e model for stochastic first-order methods](jump-system-iqc-model-for-stochastic-optimization.md)
- [Dissipation LMI certifying linear convergence via hard IQCs](iqc-dissipation-inequality-lmi-for-exponential-convergence.md)

## Sources

- B. Hu, P. Seiler, and A. Rantzer, "A unified analysis of stochastic optimization methods using jump system theory and quadratic constraints," *Proceedings of the 30th Conference on Learning Theory (COLT 2017)*, PMLR 65:1157–1189, 2017, Section 4.1, Theorem 1 with equations (19) to (23), for the model (6) and the equilibrium (18) of Section 3, [PMLR v65](https://proceedings.mlr.press/v65/hu17b.html).
