# Synchronization period in a GnRH neuron network

This page concerns a network model of GnRH neurons in which one global variable periodically synchronizes the calcium peaks of the cells. It asks how long the time between two successive synchronization episodes is, and how the model parameters set it.

**Model.** For neurons $j = 1,\dots,N$ with electrical variables $(x_j, y_j)$ of FitzHugh–Nagumo type and intracellular calcium $\mathrm{Ca}_j$, and one network-level synchronization variable $\sigma$,

$$x_j' = \tau\bigl(-y_j + 4x_j - x_j^3 - \phi_{\mathrm{fall}}(\mathrm{Ca}_j)\bigr),\qquad y_j' = \tau\varepsilon k_j\bigl(x_j + a_1 y_j + a_2 - \eta_j\,\phi_{\mathrm{syn}}(\sigma)\bigr),$$

$$\mathrm{Ca}_j' = \tau\varepsilon\Bigl(\phi_{\mathrm{rise}}(x_j) - \frac{\mathrm{Ca}_j - \mathrm{Ca}_{\mathrm{bas}}}{\tau_{\mathrm{Ca}}}\Bigr),\qquad \sigma' = \tau\Bigl(\delta\varepsilon\,\sigma - \gamma(\sigma - \sigma_0)\,\phi_\sigma\Bigl(\frac1N\sum_{i=1}^N \mathrm{Ca}_i - \mathrm{Ca}_{\mathrm{desyn}}\Bigr)\Bigr),$$

with $0 < \varepsilon \ll 1$, sigmoids $\phi_{\mathrm{syn}}(\sigma) = \bigl(1 + e^{-\rho_{\mathrm{syn}}(\sigma - \sigma_{\mathrm{on}})}\bigr)^{-1}$ and $\phi_\sigma$ of steepness $\rho_\sigma$, and $0 < \sigma_0 < \sigma_{\mathrm{on}}$. When $\sigma$ exceeds $\sigma_{\mathrm{on}}$, the input $\eta_j\phi_{\mathrm{syn}}(\sigma)$ pushes all neurons into a common firing regime (synchronized calcium peak); high mean calcium then activates $\phi_\sigma$ and resets $\sigma$ towards $\sigma_0$. Such a common firing phase is a synchronization episode. The symbols mean the following.

- $x_j$ is the electrical activity of cell $j$, and $y_j$ is its recovery variable.
- $\tau > 0$ rescales time to minutes, and $k_j > 0$ is a time-scale parameter of cell $j$ of order 1.
- $a_1 < 0$ (small) and $a_2$ are the FitzHugh–Nagumo constants.
- $\phi_{\mathrm{rise}}$ is an increasing sigmoidal function of $x$, through which electrical activity raises calcium.
- $\phi_{\mathrm{fall}}$ is an increasing positive function of calcium, bounded by a constant $\mu > 0$, through which calcium reduces electrical activity.
- $\mathrm{Ca}_{\mathrm{bas}}$ is the baseline calcium level, and $\tau_{\mathrm{Ca}} > 0$ sets the decay rate $\tau\varepsilon/\tau_{\mathrm{Ca}}$ of calcium towards it.
- $\eta_j \ge 0$ is the sensitivity of cell $j$ to the global variable $\sigma$.
- $\delta > 0$ is the small growth rate of $\sigma$, $\gamma > 0$ is the strength of its reset, and $\sigma_0$ is the reset value.
- $\mathrm{Ca}_{\mathrm{desyn}}$ is the desynchronization threshold for the mean calcium level $\frac1N\sum_{i=1}^N \mathrm{Ca}_i$.
- $\phi_{\mathrm{syn}}$ is the sigmoid above, with inflection point $\sigma_{\mathrm{on}}$ (the activation threshold) and steepness $\rho_{\mathrm{syn}} > 0$.
- $\phi_\sigma$ is an increasing sigmoid, bounded above by 1, with inflection point $0$ and steepness $\rho_\sigma > 0$. In the limit $\rho_\sigma = \infty$ it is the Heaviside function that is $0$ for negative arguments and $1$ for positive arguments.

**Proposition.** In the limit $\rho_\sigma = \infty$ (switch-like reset) and for $\gamma$ large relative to $\varepsilon$ and $\delta$, the time between two successive synchronization episodes is approximately $T_{\mathrm{syn}} = \frac{1}{\tau\varepsilon\delta}\,\ln\frac{\sigma_{\mathrm{on}}}{\sigma_0}$. Consequently, with all other parameters fixed, choosing $\delta = \ln(\sigma_{\mathrm{on}}/\sigma_0)/(\tau\varepsilon T_{\mathrm{syn}})$ gives a synchronization period approximately equal to a prescribed $T_{\mathrm{syn}} > 0$, provided that $\gamma$ remains large relative to $\varepsilon$ and to this value of $\delta$.

## Expansion

During a synchronization episode the reset term dominates ($\gamma \gg \varepsilon\delta$) and drives $\sigma$ quickly to the quasi-equilibrium $\bar\sigma = \gamma\sigma_0/(\gamma - \delta\varepsilon) = \sigma_0 + O(\varepsilon\delta/\gamma)$. Once mean calcium falls below $\mathrm{Ca}_{\mathrm{desyn}}$, the switch $\phi_\sigma$ is off and $\sigma' = \tau\delta\varepsilon\,\sigma$, so $\sigma(t) = \sigma_0 e^{\tau\varepsilon\delta t}$ reaches $\sigma_{\mathrm{on}}$ after time $\ln(\sigma_{\mathrm{on}}/\sigma_0)/(\tau\varepsilon\delta)$, when the next episode starts. The hour-scale pulse period is therefore set by a single slow growth rate rather than by the faster individual calcium oscillations, which remain asynchronous between episodes.

## Sources

- M. Krupa, A. Vidal, F. Clément, "A network model of the periodic synchronization process in the dynamics of calcium concentration in GnRH neurons", *Journal of Mathematical Neuroscience* (2013), Section 4 (Network Model), Proposition 2 with Eq. (13), and Remark 2, <https://doi.org/10.1186/2190-8567-3-4> (PMC3652785).
