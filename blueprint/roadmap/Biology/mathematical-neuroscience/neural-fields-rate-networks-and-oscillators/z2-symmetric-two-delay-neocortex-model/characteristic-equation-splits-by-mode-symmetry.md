# Characteristic equation splits by mode symmetry

This page is about the linear stability of the symmetric equilibria of a two-delay model of two identical neocortical populations. It asks how the characteristic equation of the linearization is built, and which symmetry the eigenvectors of its roots carry.

Two identical cortical populations $x_1, x_2$ with delayed self-inhibition (delay $\tau_1$) and delayed mutual excitation (delay $\tau_2$) are modelled, after non-dimensionalization, by

$$\dot x_1(t) = -x_1(t) - \alpha_1 S\big(\beta_1 x_1(t - \tau_1)\big) + \alpha_2 S\big(\beta_2 x_2(t - \tau_2)\big),$$

$$\dot x_2(t) = -x_2(t) - \alpha_1 S\big(\beta_1 x_2(t - \tau_1)\big) + \alpha_2 S\big(\beta_2 x_1(t - \tau_2)\big),$$

with $\alpha_i, \beta_i, \tau_i > 0$ and $S$ smooth with $S' > 0$ (so strictly increasing), $S(0) = 0$, $S'(0) = 1$. The system is equivariant under the swap $\xi(x_1, x_2) = (x_2, x_1)$.

A symmetric equilibrium is a constant solution $(x^*, x^*)$ with $x^* \in \mathbb{R}$. With $k_1, k_2$ as in the theorem, the linearization at it is

$$\dot u_1(t) = -u_1(t) - k_1 u_1(t - \tau_1) + k_2 u_2(t - \tau_2), \qquad \dot u_2(t) = -u_2(t) - k_1 u_2(t - \tau_1) + k_2 u_1(t - \tau_2).$$

It has a solution $u(t) = e^{\lambda t} v$ with $v \in \mathbb{C}^2$ nonzero exactly when $\Delta(\lambda) v = 0$ for the characteristic matrix

$$\Delta(\lambda) = \begin{pmatrix} \lambda + 1 + k_1 e^{-\lambda\tau_1} & -k_2 e^{-\lambda\tau_2} \\ -k_2 e^{-\lambda\tau_2} & \lambda + 1 + k_1 e^{-\lambda\tau_1} \end{pmatrix}.$$

Such a $\lambda$ is a root of the characteristic equation $\det\Delta(\lambda) = 0$, and $v$ is an eigenvector of that root.

**Theorem.** At a symmetric equilibrium put $k_1 = \alpha_1\beta_1 S'(\beta_1 x^*) > 0$ and $k_2 = \alpha_2\beta_2 S'(\beta_2 x^*) > 0$. The characteristic equation of the linearization factors as
$$\det\Delta(\lambda) = \Delta_+(\lambda)\,\Delta_-(\lambda) = 0, \qquad \Delta_\pm(\lambda) = \lambda + 1 + k_1 e^{-\lambda\tau_1} \pm k_2 e^{-\lambda\tau_2}.$$
Roots of $\Delta_-$ have eigenvectors fixed by $\xi$ (in-phase modes); roots of $\Delta_+$ have eigenvectors with $\xi v = -v$ (anti-phase modes).

## Expansion

The characteristic matrix is circulant, $\begin{pmatrix} a & -b \\ -b & a\end{pmatrix}$ with $a = \lambda + 1 + k_1 e^{-\lambda\tau_1}$ and $b = k_2 e^{-\lambda\tau_2}$. So its eigenvectors are $(1, 1)$ and $(1, -1)$, with eigenvalues $a - b$ and $a + b$.

## Sources

- S. Visser, H. G. E. Meijer, M. J. A. M. van Putten, S. A. van Gils, Analysis of stability and bifurcations of fixed points and periodic solutions of a lumped model of neocortex with two delays, Journal of Mathematical Neuroscience 2 (2012), Section 2.1 (Eq. 9 and Theorem 2). <https://doi.org/10.1186/2190-8567-2-8> PMCID: PMC3478171
