# Neutral stability of the no-winner point

This page concerns the no-winner equilibrium of a star network of adaptive phase oscillators with identical peripheral oscillators, in which every peripheral oscillator is in antiphase with the central one. It describes the linear stability of that equilibrium.

A central oscillator (CO) with phase $\theta_0$ and adaptive natural frequency $\omega_0$ is coupled to $n$ peripheral oscillators (POs) with phases $\theta_i$, natural frequencies $\omega_i$ and adaptive connection strengths $a_i$:

$$\dot\theta_0 = \omega_0 + \frac{1}{n}\sum_{j=1}^{n} a_j f(\theta_j - \theta_0), \qquad \dot\theta_i = \omega_i + b\,g(\theta_0 - \theta_i),$$

$$\dot\omega_0 = \frac{\alpha}{n}\sum_{j=1}^{n} a_j f(\theta_j - \theta_0), \qquad \dot a_i = \beta\big(-a_i + c + \gamma\,h(\theta_i - \theta_0)\big),$$

with $\alpha, \beta, \gamma, c > 0$ and $b \in \mathbb{R}$. The functions are $2\pi$-periodic; $f$ and $g$ are odd with $f'(0) > 0$, $f'(\pi) = 0$, $g'(0) > 0$, $g'(\pi) < 0$ and no zeros in $(0, \pi)$; $h$ is even, monotone on $[0, \pi]$, $0 \le h \le 1$, $h(0) = 1$, $h(\pi) = 0$, $h'(0) = h'(\pi) = 0$.

Assume identical POs, $\omega_i = \omega$. In phase differences $\phi_i = \theta_i - \theta_0$ the system has the $2n + 1$ variables $(\phi_1, \dots, \phi_n, \omega_0, a_1, \dots, a_n)$ and the equilibria $P_k = (\Phi_k, \omega, \Psi_k)$, $k = 0, \dots, n$, where $\Phi_k$ has $k$ entries $0$ and $n - k$ entries $\pi$, and $\Psi_k$ has the corresponding $k$ entries $c + \gamma$ and $n - k$ entries $c$. The no-winner point $P_0$ has all phase differences equal to $\pi$ and all amplitudes equal to $c$: every PO is in antiphase with the CO.

**Lemma.** For identical POs and $b < 0$, the no-winner point $P_0$ is stable along $2n$ directions and neutral along one.

## Expansion

At $P_k$ the conditions $h'(0) = h'(\pi) = 0$ and $f(0) = f(\pi) = 0$ make the Jacobian block-triangular: the amplitude equations contribute the eigenvalue $-\beta$ with multiplicity $n$, and the remaining $(n+1) \times (n+1)$ phase-frequency block uses $f'(\pi) = 0$, so antiphase POs do not act on the CO. Its eigenvalues are $-b\,g'(0)$ with multiplicity $k - 1$ (transverse to the in-phase cluster), $-b\,g'(\pi)$ with multiplicity $n - k$ (the antiphase POs), and a pair for the cluster mean and $\omega_0$; for $P_0$ the pair is replaced by a single zero eigenvalue.

## Sources

- O. Burylko, Y. Kazanovich, R. Borisyuk, Winner-take-all in a phase oscillator system with adaptation, Scientific Reports (2018), Proposition 2 and the Appendix (Lemma 1). <https://doi.org/10.1038/s41598-017-18666-3> PMCID: PMC5765106
