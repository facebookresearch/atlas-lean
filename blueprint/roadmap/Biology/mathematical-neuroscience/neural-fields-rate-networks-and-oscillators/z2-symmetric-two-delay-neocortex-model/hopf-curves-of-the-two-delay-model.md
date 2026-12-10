# Hopf curves of the two-delay model

This page is about the Hopf bifurcation conditions at the symmetric equilibria of a two-delay model of two identical neocortical populations. It asks for which coupling values $(k_1, k_2)$ the characteristic equation of the linearization has a pair of purely imaginary roots.

Two identical cortical populations $x_1, x_2$ with delayed self-inhibition (delay $\tau_1$) and delayed mutual excitation (delay $\tau_2$) are modelled, after non-dimensionalization, by

$$\dot x_1(t) = -x_1(t) - \alpha_1 S\big(\beta_1 x_1(t - \tau_1)\big) + \alpha_2 S\big(\beta_2 x_2(t - \tau_2)\big),$$

$$\dot x_2(t) = -x_2(t) - \alpha_1 S\big(\beta_1 x_2(t - \tau_1)\big) + \alpha_2 S\big(\beta_2 x_1(t - \tau_2)\big),$$

with $\alpha_i, \beta_i, \tau_i > 0$ and $S$ smooth with $S' > 0$ (so strictly increasing), $S(0) = 0$, $S'(0) = 1$.

At a symmetric equilibrium $(x^*, x^*)$ put $k_1 = \alpha_1\beta_1 S'(\beta_1 x^*) > 0$ and $k_2 = \alpha_2\beta_2 S'(\beta_2 x^*) > 0$. The characteristic equation of the linearization is $\Delta_+(\lambda)\,\Delta_-(\lambda) = 0$, where $\Delta_\pm(\lambda) = \lambda + 1 + k_1 e^{-\lambda\tau_1} \pm k_2 e^{-\lambda\tau_2}$. Here $\omega > 0$ is real, and $h_+(\omega)$, $h_-(\omega)$ are the points of the $(k_1, k_2)$-plane given by the formula in the statement. In the second case of the statement, $\sigma$ is not fixed in advance. It takes both values $1$ and $-1$, so the formula $k_1 + \sigma k_2 = -1/\cos(\omega\tau_1)$ describes a pair of lines, one for each sign, and the point $(k_1, k_2)$ lies on one of them.

**Theorem.** Purely imaginary roots $\pm i\omega$ lie, when $\sin(\omega(\tau_2 - \tau_1)) \ne 0$, on the curves
$$\begin{pmatrix}k_1\\k_2\end{pmatrix} = h_\pm(\omega) = \frac{-1}{\sin(\omega(\tau_2 - \tau_1))}\begin{pmatrix}\sin\omega\tau_2 & \cos\omega\tau_2\\ \mp\sin\omega\tau_1 & \mp\cos\omega\tau_1\end{pmatrix}\begin{pmatrix}1\\ \omega\end{pmatrix},$$
with $h_+$ for $\Delta_+$ and $h_-$ for $\Delta_-$, and otherwise on lines $k_1 + \sigma k_2 = -1/\cos(\omega\tau_1)$, $\sigma = \pm 1$, when $\omega = -\tan\omega\tau_1 = -\tan\omega\tau_2$.

## Expansion

The Hopf curves come from splitting $\Delta_\pm(i\omega) = 0$ into real and imaginary parts, which gives a linear system in $(k_1, k_2)$.

## Sources

- S. Visser, H. G. E. Meijer, M. J. A. M. van Putten, S. A. van Gils, Analysis of stability and bifurcations of fixed points and periodic solutions of a lumped model of neocortex with two delays, Journal of Mathematical Neuroscience 2 (2012), Section 2.2 (Theorem 6). <https://doi.org/10.1186/2190-8567-2-8> PMCID: PMC3478171
