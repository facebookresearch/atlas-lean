# Continuous dimension-free dynamics for sparse Boolean targets

Let $P\ge1$ be an integer, $h:\{-1,1\}^P\to\mathbb R$ the latent target and $\sigma,\mu_a,\mu_w$ the activation and initial laws of the one-pass SGD setting (A0 to A2). Write $z$ for a uniform point of $\{-1,1\}^P$ and $G$ for an independent standard real normal variable. The effective neuron consists of an output weight $a\in\mathbb R$, signal weights $u\in\mathbb R^P$ and a scalar $s\in\mathbb R$ representing the length of the remaining weights. For a probability law $\rho$ of these parameters with integrable $a$, the prediction and test error are

$$
F_\rho(z)=\int a\,\mathbb E_G[\sigma(\langle u,z\rangle+sG)]\,d\rho(a,u,s),\qquad
R(\rho)=\mathbb E_z[(h(z)-F_\rho(z))^2].
$$

The continuous dimension-free dynamics describe the law $\rho_t$ of $(a_t,u_t,s_t)$ at time $t\ge0$. Initially $a_0\sim\mu_a$, $u_0=0$ and $s_0=(\int w^2\,d\mu_w(w))^{1/2}$. For layer schedules $\xi^a,\xi^w$ and penalties $\lambda_a,\lambda_w\ge0$, put $q_t=\langle u_t,z\rangle+s_tG$ and $r_t(z)=h(z)-F_{\rho_t}(z)$. The particle equations are

$$
\begin{aligned}
\dot a_t&=\xi^a(t)\big(\mathbb E_{z,G}[r_t(z)\sigma(q_t)]-\lambda_a a_t\big),\\
\dot u_t&=\xi^w(t)\big(a_t\mathbb E_{z,G}[r_t(z)\sigma'(q_t)z]-\lambda_w u_t\big),\\
\dot s_t&=\xi^w(t)\big(a_t\mathbb E_{z,G}[r_t(z)\sigma'(q_t)G]-\lambda_w s_t\big).
\end{aligned}
$$

Each expectation here averages the input and Gaussian variable with the particle fixed. The layer learning rates $\xi^a,\xi^w:[0,\infty)\to[0,\infty)$ satisfy the bounds of A3′ on each finite interval $[0,T]$: for some finite $K_T$, both rates are bounded by $K_T$ and have Lipschitz constant at most $K_T$ there, and $\lambda_a,\lambda_w\le K_T$. Rates specified only for positive times are extended continuously to zero.

## Depends on

- [Strong SGD learnability with a linear sample budget](strong-sgd-linear-sample-budget.md)

## Sources

- E. Abbe, E. Boix-Adserà, and T. Misiakiewicz, *The merged-staircase property: a necessary and nearly sufficient condition for SGD learning of sparse functions on two-layer neural networks*, Proceedings of the 35th Conference on Learning Theory (COLT 2022), PMLR 178, 4782–4887, Section 3, A3′, (3) and the test error following (DF-PDE), and Appendix B.1, (7) to (9). <https://proceedings.mlr.press/v178/abbe22a.html>
