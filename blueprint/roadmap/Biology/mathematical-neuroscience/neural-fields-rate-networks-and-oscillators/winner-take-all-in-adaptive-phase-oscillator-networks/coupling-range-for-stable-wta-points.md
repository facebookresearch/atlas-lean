# Coupling range for stable WTA points

This page considers a star network of adaptive phase oscillators with identical peripheral oscillators and coupling functions of prescribed slope at zero. It asks for which values of the feedback coupling from the central oscillator the winner-take-all equilibria are stable, and how this depends on the number of oscillators.

A central oscillator (CO) with phase $\theta_0$ and adaptive natural frequency $\omega_0$ is coupled to $n$ peripheral oscillators (POs) with phases $\theta_i$, natural frequencies $\omega_i$ and adaptive connection strengths $a_i$:

$$\dot\theta_0 = \omega_0 + \frac{1}{n}\sum_{j=1}^{n} a_j f(\theta_j - \theta_0), \qquad \dot\theta_i = \omega_i + b\,g(\theta_0 - \theta_i),$$

$$\dot\omega_0 = \frac{\alpha}{n}\sum_{j=1}^{n} a_j f(\theta_j - \theta_0), \qquad \dot a_i = \beta\big(-a_i + c + \gamma\,h(\theta_i - \theta_0)\big),$$

with $\alpha, \beta, \gamma, c > 0$ and $b \in \mathbb{R}$. The functions are $2\pi$-periodic; $f$ and $g$ are odd with $f'(0) > 0$, $f'(\pi) = 0$, $g'(0) > 0$, $g'(\pi) < 0$ and no zeros in $(0, \pi)$; $h$ is even, monotone on $[0, \pi]$, $0 \le h \le 1$, $h(0) = 1$, $h(\pi) = 0$, $h'(0) = h'(\pi) = 0$. Here $\nu$ denotes the slope $f'(0)$ of $f$ at zero.

Assume identical POs, $\omega_i = \omega$. In phase differences $\phi_i = \theta_i - \theta_0$ the system has the equilibria $P_k = (\Phi_k, \omega, \Psi_k)$, $k = 0, \dots, n$, where $\Phi_k$ has $k$ entries $0$ and $n - k$ entries $\pi$, and $\Psi_k$ has the corresponding $k$ entries $c + \gamma$ and $n - k$ entries $c$ (with $\binom{n}{k}$ copies of each by permutation symmetry). The WTA points are the $n$ points $P_1$: in each, exactly one PO is in phase with the CO at amplitude $c + \gamma$ and all others are in antiphase at amplitude $c$.

**Theorem.** For identical POs and $n \ge 2$, when $f'(0) = \nu$ and $g'(0) = 1$, the WTA points are stable exactly for $-(c+\gamma)\nu/n < b < 0$, so for $b < 0$ and $n \ge -(c+\gamma)\nu/b$ no stable WTA point exists.

## Sources

- O. Burylko, Y. Kazanovich, R. Borisyuk, Winner-take-all in a phase oscillator system with adaptation, Scientific Reports (2018), section "Identical peripheral oscillators", remarks following Proposition 2. <https://doi.org/10.1038/s41598-017-18666-3> PMCID: PMC5765106
