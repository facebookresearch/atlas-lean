# Wei–Winter and Kolokolnikov–Ward–Wei spike solutions in morphogenesis

This node covers the singular-perturbation spike-existence, stability, and self-replication theorems of J. Wei and M. Winter (2001, 2002) and T. Kolokolnikov, M. J. Ward, and J. Wei (2005) for the Gierer–Meinhardt activator–inhibitor and Gray–Scott reaction–diffusion systems in the small-activator-diffusivity regime $\varepsilon \ll 1$. Consider the 1D Gierer–Meinhardt system on $(-1, 1)$ with Neumann boundary conditions:

$$
a_t = \varepsilon^2 a_{xx} - a + \frac{a^p}{h^q}, \qquad \tau\, h_t = D\, h_{xx} - h + \frac{a^r}{h^s}.
$$

Using Lyapunov–Schmidt reduction and nonlocal eigenvalue problems (NLEPs), Wei, Winter, Ward, and Kolokolnikov proved:

1. *Multi-spike existence*: For $\varepsilon \ll 1$ and $K \ge 1$, symmetric $K$-spike steady states exist with exponentially localized activator pulses shaped like the homoclinic ground state $w(y)$ ($w'' - w + w^p = 0$).
2. *Competition and Hopf thresholds*: Linearization reduces to an exact NLEP yielding a critical inhibitor diffusivity threshold $D_K$ above which a $K$-spike pattern undergoes a competition (coarsening) instability destroying spikes, and a critical relaxation time $\tau_H$ above which spike amplitudes oscillate via Hopf bifurcation.
3. *Pulse self-replication* (Gray–Scott): Explicit saddle-node fold threshold in the core problem below which a single mesa/spike loses existence and splits into two localized pulses.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Ground-state homoclinic profile $w$ of $w'' - w + w^p = 0$ and Lyapunov–Schmidt construction of $K$-spike steady states for $\varepsilon \ll 1$ in the Gierer–Meinhardt system.
2. Derivation and spectral analysis of the Nonlocal Eigenvalue Problem (NLEP) determining the exact large-eigenvalue competition threshold $D_K$ and oscillatory Hopf threshold $\tau_H$.
3. Core-problem fold analysis for the Gray–Scott model establishing the spike self-replication threshold (Kolokolnikov–Ward–Wei, 2005).

## Sources

- J. Wei and M. Winter, "Spikes for the two-dimensional Gierer–Meinhardt system: the weak coupling case", *Journal of Nonlinear Science* 11 (2001), 415–458.
- M. J. Ward and J. Wei, "Hopf bifurcations and oscillatory instabilities of spike solutions for the one-dimensional Gierer–Meinhardt model", *Journal of Nonlinear Science* 13 (2003), 209–264.
- T. Kolokolnikov, M. J. Ward, and J. Wei, "The existence and stability of spike equilibria in the one-dimensional Gray–Scott model: the pulse-splitting regime", *Physica D* 202 (2005), 258–293.
