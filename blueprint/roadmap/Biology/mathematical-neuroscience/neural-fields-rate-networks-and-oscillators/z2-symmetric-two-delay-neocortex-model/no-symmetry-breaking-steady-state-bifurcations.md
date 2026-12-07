# No symmetry-breaking steady-state bifurcations

This page is about how the symmetric equilibria of a two-delay model of two identical neocortical populations can lose stability through a real eigenvalue at zero. It asks when such a zero eigenvalue occurs, and whether it can break the swap symmetry of the two populations.

Two identical cortical populations $x_1, x_2$ with delayed self-inhibition (delay $\tau_1$) and delayed mutual excitation (delay $\tau_2$) are modelled, after non-dimensionalization, by

$$\dot x_1(t) = -x_1(t) - \alpha_1 S\big(\beta_1 x_1(t - \tau_1)\big) + \alpha_2 S\big(\beta_2 x_2(t - \tau_2)\big),$$

$$\dot x_2(t) = -x_2(t) - \alpha_1 S\big(\beta_1 x_2(t - \tau_1)\big) + \alpha_2 S\big(\beta_2 x_1(t - \tau_2)\big),$$

with $\alpha_i, \beta_i, \tau_i > 0$ and $S$ smooth with $S' > 0$ (so strictly increasing), $S(0) = 0$, $S'(0) = 1$. The system is equivariant under the swap $\xi(x_1, x_2) = (x_2, x_1)$.

At a symmetric equilibrium $(x^*, x^*)$ put $k_1 = \alpha_1\beta_1 S'(\beta_1 x^*) > 0$ and $k_2 = \alpha_2\beta_2 S'(\beta_2 x^*) > 0$. The linearization is $\dot u_1(t) = -u_1(t) - k_1 u_1(t - \tau_1) + k_2 u_2(t - \tau_2)$ and $\dot u_2(t) = -u_2(t) - k_1 u_2(t - \tau_1) + k_2 u_1(t - \tau_2)$. Its eigenvalues are the roots $\lambda$ of $\Delta_+(\lambda)\,\Delta_-(\lambda) = 0$, where $\Delta_\pm(\lambda) = \lambda + 1 + k_1 e^{-\lambda\tau_1} \pm k_2 e^{-\lambda\tau_2}$. Roots of $\Delta_-$ have eigenvectors fixed by $\xi$ (in-phase modes), and roots of $\Delta_+$ have eigenvectors $v$ with $\xi v = -v$ (anti-phase modes). A steady-state bifurcation is one where a real eigenvalue passes through zero. It is symmetry-breaking when the critical eigenvector is not fixed by $\xi$.

**Theorem.** The linearization has a zero eigenvalue if and only if $1 + k_1 + k_2 = 0$ or $1 + k_1 - k_2 = 0$. Since $k_1, k_2 > 0$, only the second (in-phase) condition can hold, so there are no symmetry-breaking steady-state bifurcations.

## Sources

- S. Visser, H. G. E. Meijer, M. J. A. M. van Putten, S. A. van Gils, Analysis of stability and bifurcations of fixed points and periodic solutions of a lumped model of neocortex with two delays, Journal of Mathematical Neuroscience 2 (2012), Section 2.2 (Theorem 5 and the remark after it). <https://doi.org/10.1186/2190-8567-2-8> PMCID: PMC3478171
