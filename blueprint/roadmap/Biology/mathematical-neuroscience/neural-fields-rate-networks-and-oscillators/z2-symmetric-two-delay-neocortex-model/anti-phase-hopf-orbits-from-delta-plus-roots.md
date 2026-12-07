# Anti-phase Hopf orbits from Delta-plus roots

This page is about the periodic solutions that branch off the symmetric equilibria of a two-delay model of two identical neocortical populations when a simple root of one factor of the characteristic equation reaches the imaginary axis. It asks how the two components of these oscillations are related.

Two identical cortical populations $x_1, x_2$ with delayed self-inhibition (delay $\tau_1$) and delayed mutual excitation (delay $\tau_2$) are modelled, after non-dimensionalization, by

$$\dot x_1(t) = -x_1(t) - \alpha_1 S\big(\beta_1 x_1(t - \tau_1)\big) + \alpha_2 S\big(\beta_2 x_2(t - \tau_2)\big),$$

$$\dot x_2(t) = -x_2(t) - \alpha_1 S\big(\beta_1 x_2(t - \tau_1)\big) + \alpha_2 S\big(\beta_2 x_1(t - \tau_2)\big),$$

with $\alpha_i, \beta_i, \tau_i > 0$ and $S$ smooth with $S' > 0$ (so strictly increasing), $S(0) = 0$, $S'(0) = 1$. The system is equivariant under the swap $\xi(x_1, x_2) = (x_2, x_1)$.

At a symmetric equilibrium $(x^*, x^*)$, with $x^* \in \mathbb{R}$, put $k_1 = \alpha_1\beta_1 S'(\beta_1 x^*) > 0$ and $k_2 = \alpha_2\beta_2 S'(\beta_2 x^*) > 0$. The characteristic matrix of the linearization is

$$\Delta(\lambda) = \begin{pmatrix} \lambda + 1 + k_1 e^{-\lambda\tau_1} & -k_2 e^{-\lambda\tau_2} \\ -k_2 e^{-\lambda\tau_2} & \lambda + 1 + k_1 e^{-\lambda\tau_1} \end{pmatrix},$$

and its characteristic equation is $\det\Delta(\lambda) = \Delta_+(\lambda)\,\Delta_-(\lambda) = 0$, where $\Delta_\pm(\lambda) = \lambda + 1 + k_1 e^{-\lambda\tau_1} \pm k_2 e^{-\lambda\tau_2}$. A root $i\omega_0$, $\omega_0 > 0$, of $\Delta_+$ is simple when its algebraic multiplicity is one. A Hopf bifurcation through it is one where this root lies on the imaginary axis and small periodic solutions branch off the equilibrium. The critical eigenvector $p$ is a nonzero vector in $\mathbb{C}^2$ with $\Delta(i\omega_0)\,p = 0$. The period $T$ of a periodic solution is the smallest $T > 0$ with $x(t + T) = x(t)$ for all $t$. A periodic solution is anti-phase when its two components are equal up to a shift of half a period.

**Theorem.** A Hopf bifurcation through a simple root of $\Delta_+$ produces anti-phase periodic solutions with $x_1(t) = x_2(t + T/2)$, $T$ the period.

## Expansion

The anti-phase symmetry of the bifurcating orbit follows because the critical eigenvector satisfies $\xi p = -p$ and the equation commutes with $\xi$, so a half-period shift acts as the swap.

## Sources

- S. Visser, H. G. E. Meijer, M. J. A. M. van Putten, S. A. van Gils, Analysis of stability and bifurcations of fixed points and periodic solutions of a lumped model of neocortex with two delays, Journal of Mathematical Neuroscience 2 (2012), Section 2.2 (Theorem 7). <https://doi.org/10.1186/2190-8567-2-8> PMCID: PMC3478171
