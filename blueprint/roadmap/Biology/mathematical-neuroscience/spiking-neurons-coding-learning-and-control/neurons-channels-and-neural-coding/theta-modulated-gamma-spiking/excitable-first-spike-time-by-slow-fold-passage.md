# Excitable first spike time by slow fold passage

This page treats the excitable regime of a theta-modulated theta neuron. There the cell can spike only while slow theta input pushes it past a SNIC bifurcation. The page asks how long the first spike of a theta cycle takes to appear.

An excitatory gamma cell with phase $\theta_E \in [-\pi, \pi)$ receives slow periodic input of phase $\Theta$:

$$\frac{d\theta_E}{dt} = (1 - \cos\theta_E) + \bigl(I_E + \lambda(1 + \cos\Theta)\bigr)(1 + \cos\theta_E), \qquad \frac{d\Theta}{dt} = \varepsilon_\Theta\,\omega,$$

with constant drive $I_E$, coupling strength $\lambda > 0$, frequency parameter $\omega > 0$ and $0 < \varepsilon_\Theta \ll 1$. A spike is the crossing $\theta_E = \pi$. Inhibition is inactive before the first spike of a cycle, which starts at $\Theta = -\pi$, $t = 0$. $T_1$ is the time of that first spike.

**Excitable regime ($I_E < 0 < 2\lambda + I_E$): slow passage.** Spiking is possible only while $I_E + \lambda(1 + \cos\Theta) > 0$. Let $\Theta_0 \in (-\pi, 0)$ solve $\cos\Theta_0 = -(\lambda + I_E)/\lambda$, where the cell crosses the SNIC bifurcation, and let $a = 2\sqrt{-I_E(2\lambda + I_E)}$. Near $(\theta_E, \Theta) = (0, \Theta_0)$, in the rescaled coordinates $x = \theta_E/2$ and $y = a(\Theta - \Theta_0)/2$ and with higher-order terms dropped, the system reduces to $\dot x = y + x^2$, $\dot y = \tilde\varepsilon$ with $\tilde\varepsilon = a\varepsilon_\Theta\omega/2$. This is the reduced system. Here $\delta > 0$ is a fixed, sufficiently small number, and $J_\nu$ is the Bessel function of the first kind of order $\nu$. Let $\Omega_0 \approx -2.34$ be the smallest zero in absolute value of $J_{-1/3}(\tfrac23|y|^{3/2}) + J_{1/3}(\tfrac23|y|^{3/2})$, read on the negative axis. Let $C_0$ be the constant $C_0 = -2^{1/3}\,\Omega_0/(\omega a)^{1/3}$, which is positive because $\Omega_0 < 0$.

**Proposition.** For the reduced system, a trajectory starting on the attracting branch of the nullcline $y = -x^2$ meets the line $x = \delta$ at height $h(\tilde\varepsilon) = -\Omega_0\,\tilde\varepsilon^{2/3} + O(\tilde\varepsilon\ln\tilde\varepsilon)$, where $\Omega_0 \approx -2.34$ is the smallest zero in absolute value of $J_{-1/3}(\tfrac23|y|^{3/2}) + J_{1/3}(\tfrac23|y|^{3/2})$, read on the negative axis. Consequently
$$T_1 = \frac{\Theta_0 + \pi}{\varepsilon_\Theta\,\omega} + C_0\,\varepsilon_\Theta^{-1/3} + O(\ln\varepsilon_\Theta), \qquad C_0 = -\frac{2^{1/3}\,\Omega_0}{(\omega a)^{1/3}} > 0.$$

## Expansion

The first term of $T_1$ is the time for the slow phase to reach the bifurcation value $\Theta_0$. The second is the delay of the jump past the fold, the classical $\varepsilon^{2/3}$ law for slow passage through a fold, which converts to an $\varepsilon_\Theta^{-1/3}$ time because $y$ moves at speed $\tilde\varepsilon$. The local reduction is the Riccati equation $dx/dy = (y + x^2)/\varepsilon$, solved by ratios of Bessel functions $J_{\pm1/3}, J_{\pm2/3}$. The trajectory blows up where the denominator first vanishes, which gives $\Omega_0$. Geometric singular perturbation theory and blow-up of the non-hyperbolic point make the estimate rigorous.

## Sources

- L. Fontolan, M. Krupa, A. Hyafil, B. Gutkin, "Analytical insights on theta-gamma coupled neural oscillators", Journal of Mathematical Neuroscience (2013), Section 4 (Time to First Spike, Excitable Case), Proposition 1 and Eqs. (16)–(18), <https://doi.org/10.1186/2190-8567-3-16>, PMCID PMC3848946.
