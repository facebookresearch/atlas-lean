# Asymptotic bounds on the adaptive amplitudes

This page concerns the adaptive connection strengths, or amplitudes, of the peripheral oscillators in a star network of adaptive phase oscillators. It asks where these amplitudes lie at large times, whatever the initial condition.

A central oscillator (CO) with phase $\theta_0$ and adaptive natural frequency $\omega_0$ is coupled to $n$ peripheral oscillators (POs) with phases $\theta_i$, natural frequencies $\omega_i$ and adaptive connection strengths $a_i$, all functions of time $t$:

$$\dot\theta_0 = \omega_0 + \frac{1}{n}\sum_{j=1}^{n} a_j f(\theta_j - \theta_0), \qquad \dot\theta_i = \omega_i + b\,g(\theta_0 - \theta_i),$$

$$\dot\omega_0 = \frac{\alpha}{n}\sum_{j=1}^{n} a_j f(\theta_j - \theta_0), \qquad \dot a_i = \beta\big(-a_i + c + \gamma\,h(\theta_i - \theta_0)\big),$$

with $\alpha, \beta, \gamma, c > 0$ and $b \in \mathbb{R}$, for $i = 1, \dots, n$. The functions are $2\pi$-periodic; $f$ and $g$ are odd with $f'(0) > 0$, $f'(\pi) = 0$, $g'(0) > 0$, $g'(\pi) < 0$ and no zeros in $(0, \pi)$; $h$ is even, monotone on $[0, \pi]$, $0 \le h \le 1$, $h(0) = 1$, $h(\pi) = 0$, $h'(0) = h'(\pi) = 0$.

**Proposition.** For every $\varepsilon > 0$ and every initial condition there is $t_1$ such that $c - \varepsilon \le a_i(t) \le c + \gamma + \varepsilon$ for all $t > t_1$ and all $i$.

## Expansion

The amplitude bound follows from solving the linear amplitude equation with $0 \le h \le 1$.

## Sources

- O. Burylko, Y. Kazanovich, R. Borisyuk, Winner-take-all in a phase oscillator system with adaptation, Scientific Reports (2018), Proposition 3. <https://doi.org/10.1038/s41598-017-18666-3> PMCID: PMC5765106
