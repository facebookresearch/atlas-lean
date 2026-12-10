# In-phase Hopf orbits from Delta-minus roots

This page is about the periodic solutions that branch off the symmetric equilibria of a two-delay model of two identical neocortical populations when roots of one factor of the characteristic equation reach the imaginary axis. It asks which symmetry these oscillations have.

Two identical cortical populations $x_1, x_2$ with delayed self-inhibition (delay $\tau_1$) and delayed mutual excitation (delay $\tau_2$) are modelled, after non-dimensionalization, by

$$\dot x_1(t) = -x_1(t) - \alpha_1 S\big(\beta_1 x_1(t - \tau_1)\big) + \alpha_2 S\big(\beta_2 x_2(t - \tau_2)\big),$$

$$\dot x_2(t) = -x_2(t) - \alpha_1 S\big(\beta_1 x_2(t - \tau_1)\big) + \alpha_2 S\big(\beta_2 x_1(t - \tau_2)\big),$$

with $\alpha_i, \beta_i, \tau_i > 0$ and $S$ smooth with $S' > 0$ (so strictly increasing), $S(0) = 0$, $S'(0) = 1$. The system is equivariant under the swap $\xi(x_1, x_2) = (x_2, x_1)$.

At a symmetric equilibrium $(x^*, x^*)$, with $x^* \in \mathbb{R}$, put $k_1 = \alpha_1\beta_1 S'(\beta_1 x^*) > 0$ and $k_2 = \alpha_2\beta_2 S'(\beta_2 x^*) > 0$. The characteristic equation of the linearization is $\Delta_+(\lambda)\,\Delta_-(\lambda) = 0$, where $\Delta_\pm(\lambda) = \lambda + 1 + k_1 e^{-\lambda\tau_1} \pm k_2 e^{-\lambda\tau_2}$. A Hopf bifurcation through $\Delta_-$ is one where a pair of roots $\pm i\omega_0$, $\omega_0 > 0$, of $\Delta_-$ lies on the imaginary axis and small periodic solutions branch off the equilibrium. A periodic solution is in-phase when $x_1(t) = x_2(t)$ for all $t$, that is, when it is fixed by $\xi$.

**Theorem.** A Hopf bifurcation through $\Delta_-$ produces in-phase periodic solutions.

## Sources

- S. Visser, H. G. E. Meijer, M. J. A. M. van Putten, S. A. van Gils, Analysis of stability and bifurcations of fixed points and periodic solutions of a lumped model of neocortex with two delays, Journal of Mathematical Neuroscience 2 (2012), Section 2.2 (remark before Theorem 7, which credits Theorem 2). <https://doi.org/10.1186/2190-8567-2-8> PMCID: PMC3478171
