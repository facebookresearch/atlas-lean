# Purely imaginary eigenvalue (Hopf onset) criterion for a Wilson–Cowan node

Linearizing a refractory-free Wilson–Cowan excitatory–inhibitory node around an equilibrium yields purely imaginary Hopf eigenvalues if and only if excitatory self-amplification balances inhibitory damping while the E–I feedback loop exceeds the squared inhibitory decay rate.

**Theorem.** Consider a single refractory-free Wilson–Cowan node ($r_E = r_I = 0$, $\tau_E, \tau_I > 0$, $c_{EE}, c_{EI}, c_{IE}, c_{II} > 0$):

$$
\tau_E \dot{E} = -E + S_E(c_{EE} E - c_{EI} I + P), \qquad \tau_I \dot{I} = -I + S_I(c_{IE} E - c_{II} I + Q),
$$

at an equilibrium $(E^*, I^*)$ where $S_E, S_I$ are $C^1$ with positive slopes $s_E = S_E'(c_{EE} E^* - c_{EI} I^* + P) > 0$ and $s_I = S_I'(c_{IE} E^* - c_{II} I^* + Q) > 0$. If $S_E$ and $S_I$ are also smooth, strictly increasing and $[0, 1]$-valued, this node is the [coupled Wilson–Cowan connectome model](coupled-wilson-cowan-connectome-model.md) with one region, coupling strength $0$ and refractory constants $0$. The $2 \times 2$ Jacobian is

$$
J_0 = \begin{pmatrix} (c_{EE} s_E - 1)/\tau_E & -c_{EI} s_E / \tau_E \\ c_{IE} s_I / \tau_I & -(c_{II} s_I + 1)/\tau_I \end{pmatrix}.
$$

Then $J_0$ has a pair of nonzero purely imaginary eigenvalues $\pm i\omega_0$ ($\omega_0 > 0$) if and only if both conditions hold:

$$
c_{EE} s_E - 1 = \frac{\tau_E}{\tau_I}(c_{II} s_I + 1), \qquad c_{EI} c_{IE} s_E s_I > \frac{\tau_E}{\tau_I}(c_{II} s_I + 1)^2,
$$

in which case the emergent oscillation angular frequency is

$$
\omega_0 = \sqrt{\frac{c_{EI} c_{IE} s_E s_I}{\tau_E \tau_I} - \frac{(c_{II} s_I + 1)^2}{\tau_I^2}} > 0.
$$

**Derivation.** A real $2 \times 2$ matrix $J_0$ has eigenvalues $\pm i\omega_0$ ($\omega_0 > 0$) if and only if $\operatorname{tr} J_0 = 0$ and $\det J_0 = \omega_0^2 > 0$. Setting $\operatorname{tr} J_0 = 0$ (where $\operatorname{tr} J_0 = a + d$) gives the first equality, forcing $a = -d = (c_{II} s_I + 1)/\tau_I$. Substituting into $\det J_0 = ad - bc = -d^2 + c_{EI} c_{IE} s_E s_I / (\tau_E\tau_I)$ gives the exact positivity inequality and frequency $\omega_0$.

## Sources

- H. R. Wilson and J. D. Cowan, "Excitatory and inhibitory interactions in localized populations of model neurons," *Biophysical Journal* 12(1) (1972), 1–24, §3. <https://doi.org/10.1016/S0006-3495(72)86068-5>
- F. C. Hoppensteadt and E. M. Izhikevich, *Weakly Connected Neural Networks*, Springer, 1997, Ch. 2. <https://doi.org/10.1007/978-1-4612-1828-9>
- G. B. Ermentrout and D. H. Terman, *Mathematical Foundations of Neuroscience*, Springer, 2010, Ch. 11. <https://doi.org/10.1007/978-0-387-87708-2>
