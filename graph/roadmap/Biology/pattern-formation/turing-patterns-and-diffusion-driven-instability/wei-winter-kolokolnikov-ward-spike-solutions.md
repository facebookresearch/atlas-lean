# Wei–Winter and Kolokolnikov–Ward–Wei spike solutions in morphogenesis

This node covers spike solutions of the Gierer–Meinhardt activator–inhibitor and Gray–Scott reaction–diffusion systems in the small-activator-diffusivity regime $\varepsilon \ll 1$: one-dimensional multi-spike equilibria and their competition thresholds (D. Iron, M. J. Ward, and J. Wei, 2001), their Hopf thresholds (M. J. Ward and J. Wei, 2003), Gray–Scott pulse splitting (T. Kolokolnikov, M. J. Ward, and J. Wei, 2005), and the two-dimensional multi-spike theory of J. Wei and M. Winter (2001). Consider the 1D Gierer–Meinhardt system on $(-1, 1)$ with Neumann boundary conditions:

$$
a_t = \varepsilon^2 a_{xx} - a + \frac{a^p}{h^q}, \qquad \tau\, h_t = D\, h_{xx} - h + \frac{a^r}{h^s},
$$

where $a$ and $h$ are the activator and inhibitor concentrations, $D > 0$ is the inhibitor diffusivity, $\tau \ge 0$ is the inhibitor time constant (the ratio of the inhibitor's reaction time scale to the activator's), and the exponents satisfy $p > 1$, $q > 0$, $r > 0$, $s \ge 0$ and $(p - 1)/q < r/(s + 1)$.

1. *Multi-spike equilibria*: For $\varepsilon \ll 1$ and $K \ge 1$, symmetric $K$-spike steady states, whose activator spikes have equal heights and are shaped like the homoclinic ground state $w(y)$ of $w'' - w + w^p = 0$, are constructed by matched asymptotic expansions (Iron, Ward, and Wei, 2001).
2. *Competition and Hopf thresholds*: Linearizing about a $K$-spike equilibrium gives a nonlocal eigenvalue problem (NLEP) for the $O(1)$ eigenvalues. For $K \ge 2$ and a range of the parameters, Iron, Ward, and Wei (2001) show asymptotically that these eigenvalues lie in the left half-plane only when $D < D_K$, an explicit critical inhibitor diffusivity above which the pattern undergoes a competition (coarsening) instability that annihilates spikes; the small $O(\varepsilon^2)$ eigenvalues impose a stricter threshold $D_K^* < D_K$. Ward and Wei (2003) derive a critical time constant $\tau_H$ above which spike amplitudes oscillate via a Hopf bifurcation.
3. *Pulse self-replication* (Gray–Scott): Explicit saddle-node fold threshold in the core problem below which a single mesa/spike loses existence and splits into two localized pulses.

In two dimensions, for the case $(p, q, r, s) = (2, 1, 2, 0)$ in a bounded domain, Wei and Winter (2001) rigorously prove the existence and stability of multi-spike steady states in the weak coupling regime and, under a geometric condition on the spike locations, a threshold in the inhibitor diffusivity: the pattern is stable below it and unstable above it.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Ground-state homoclinic profile $w$ of $w'' - w + w^p = 0$ and matched-asymptotic construction of $K$-spike steady states for $\varepsilon \ll 1$ in the one-dimensional Gierer–Meinhardt system.
2. Derivation and spectral analysis of the Nonlocal Eigenvalue Problem (NLEP) determining the large-eigenvalue competition threshold $D_K$ (Iron–Ward–Wei, 2001) and oscillatory Hopf threshold $\tau_H$ (Ward–Wei, 2003).
3. Core-problem fold analysis for the Gray–Scott model establishing the spike self-replication threshold (Kolokolnikov–Ward–Wei, 2005).

## Sources

- D. Iron, M. J. Ward, and J. Wei, "The stability of spike solutions to the one-dimensional Gierer–Meinhardt model", *Physica D* 150 (2001), 25–62.
- J. Wei and M. Winter, "Spikes for the two-dimensional Gierer–Meinhardt system: the weak coupling case", *Journal of Nonlinear Science* 11 (2001), 415–458.
- M. J. Ward and J. Wei, "Hopf bifurcations and oscillatory instabilities of spike solutions for the one-dimensional Gierer–Meinhardt model", *Journal of Nonlinear Science* 13 (2003), 209–264.
- T. Kolokolnikov, M. J. Ward, and J. Wei, "The existence and stability of spike equilibria in the one-dimensional Gray–Scott model: the pulse-splitting regime", *Physica D* 202 (2005), 258–293.
