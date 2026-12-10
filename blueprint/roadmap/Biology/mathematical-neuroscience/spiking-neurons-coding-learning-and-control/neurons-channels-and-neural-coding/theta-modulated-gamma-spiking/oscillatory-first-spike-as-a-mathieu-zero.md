# Oscillatory first spike as a Mathieu zero

This page asks when a theta-modulated theta neuron with positive constant drive fires its first spike of a theta cycle, before recurrent inhibition acts. It also shows how that time is read off a linear equation with a periodic coefficient.

An excitatory gamma cell with phase $\theta_E \in [-\pi, \pi)$ receives slow periodic input of phase $\Theta$:

$$\frac{d\theta_E}{dt} = (1 - \cos\theta_E) + \bigl(I_E + \lambda(1 + \cos\Theta)\bigr)(1 + \cos\theta_E), \qquad \frac{d\Theta}{dt} = \varepsilon_\Theta\,\omega,$$

with constant drive $I_E$, coupling strength $\lambda > 0$, frequency parameter $\omega$ and $0 < \varepsilon_\Theta \ll 1$, so the theta input has angular frequency $\varepsilon_\Theta\omega$. A spike is the crossing $\theta_E = \pi$. Inhibition is inactive before the first spike of a cycle, which starts at $\Theta = -\pi$, $t = 0$. The oscillatory regime is $I_E > 0$.

Write $V_E$ for the membrane voltage $\tan(\theta_E/2)$, and write $\dot V_E$, $u'$ and $u''$ for derivatives with respect to $t$. Set

$$z = \frac{\varepsilon_\Theta\omega t}{2}, \qquad a = \frac{4(I_E + \lambda)}{\varepsilon_\Theta^2\omega^2}, \qquad q = \frac{2\lambda}{\varepsilon_\Theta^2\omega^2}.$$

$\mathrm{Ce}(a,q,z)$ and $\mathrm{Se}(a,q,z)$ are the even and odd Mathieu functions. $T_1$ is the time of the first spike after $t = 0$.

**Proposition.** In the oscillatory regime ($I_E > 0$), with $V_E = \tan(\theta_E/2)$ the model is the quadratic integrate-and-fire neuron $\dot V_E = V_E^2 + I_E + \lambda(1 + \cos(\varepsilon_\Theta\omega t - \pi))$ with reset from $+\infty$ to $-\infty$. The substitution $V_E = -u'/u$ linearizes it to $u'' = -(I_E + \lambda(1 + \cos(\varepsilon_\Theta\omega t - \pi)))\,u$, and with $z$, $a$ and $q$ as above this is the Mathieu equation $\dfrac{d^2u}{dz^2} = -(a - 2q\cos 2z)\,u$. Spike times are the zeros of the solution $u$ (a combination of the Mathieu functions $\mathrm{Ce}(a,q,z)$ and $\mathrm{Se}(a,q,z)$ fixed by $V_E(0) = -\infty$), so the first spike time $T_1$ is the first positive zero of $u$, rescaled back to $t$.

## Expansion

In the oscillatory regime the first gamma spike is controlled mainly by the coupling $\lambda$ and the theta frequency. Spike times later in the cycle also depend on recurrent inhibition.

## Sources

- L. Fontolan, M. Krupa, A. Hyafil, B. Gutkin, "Analytical insights on theta-gamma coupled neural oscillators", Journal of Mathematical Neuroscience (2013), Section 3 (Time to First Spike, Oscillator Case), Eqs. (2)–(7), <https://doi.org/10.1186/2190-8567-3-16>, PMCID PMC3848946.
