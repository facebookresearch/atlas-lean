# Scaling invariance in a GnRH neuron network

This page concerns a network model of GnRH neurons in which one global variable periodically synchronizes the calcium dynamics of the cells. It asks how the calcium outputs of the model depend on the reset value, the activation threshold and the activation steepness of that global variable.

**Model.** For neurons $j = 1,\dots,N$ with electrical variables $(x_j, y_j)$ of FitzHugh–Nagumo type and intracellular calcium $\mathrm{Ca}_j$, and one network-level synchronization variable $\sigma$,

$$x_j' = \tau\bigl(-y_j + 4x_j - x_j^3 - \phi_{\mathrm{fall}}(\mathrm{Ca}_j)\bigr),\qquad y_j' = \tau\varepsilon k_j\bigl(x_j + a_1 y_j + a_2 - \eta_j\,\phi_{\mathrm{syn}}(\sigma)\bigr),$$

$$\mathrm{Ca}_j' = \tau\varepsilon\Bigl(\phi_{\mathrm{rise}}(x_j) - \frac{\mathrm{Ca}_j - \mathrm{Ca}_{\mathrm{bas}}}{\tau_{\mathrm{Ca}}}\Bigr),\qquad \sigma' = \tau\Bigl(\delta\varepsilon\,\sigma - \gamma(\sigma - \sigma_0)\,\phi_\sigma\Bigl(\frac1N\sum_{i=1}^N \mathrm{Ca}_i - \mathrm{Ca}_{\mathrm{desyn}}\Bigr)\Bigr),$$

with $0 < \varepsilon \ll 1$, sigmoids $\phi_{\mathrm{syn}}(\sigma) = \bigl(1 + e^{-\rho_{\mathrm{syn}}(\sigma - \sigma_{\mathrm{on}})}\bigr)^{-1}$ and $\phi_\sigma$ of steepness $\rho_\sigma$, and $0 < \sigma_0 < \sigma_{\mathrm{on}}$. The symbols mean the following.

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
- $\phi_\sigma$ is an increasing sigmoid, bounded above by 1, with inflection point $0$ and steepness $\rho_\sigma > 0$.

**Proposition.** For every $\alpha > 0$, the calcium outputs $\mathrm{Ca}_j$ are unchanged when $(\sigma_0, \sigma_{\mathrm{on}}, \rho_{\mathrm{syn}})$ is replaced by $(\alpha\sigma_0, \alpha\sigma_{\mathrm{on}}, \rho_{\mathrm{syn}}/\alpha)$, provided that the initial value $\sigma(0)$ is replaced by $\alpha\sigma(0)$ and all other parameters and the initial values of $x_j$, $y_j$ and $\mathrm{Ca}_j$ are kept. More precisely, if $(x_j, y_j, \mathrm{Ca}_j)_{j=1}^N$ together with $\sigma$ is a solution of the system above with parameters $(\sigma_0, \sigma_{\mathrm{on}}, \rho_{\mathrm{syn}})$, then $(x_j, y_j, \mathrm{Ca}_j)_{j=1}^N$ together with $\alpha\sigma$ is a solution of the same system with parameters $(\alpha\sigma_0, \alpha\sigma_{\mathrm{on}}, \rho_{\mathrm{syn}}/\alpha)$.

## Expansion

This follows by substituting $\sigma \mapsto \alpha\sigma$: the $\sigma$-equation is linear-affine in $(\sigma, \sigma_0)$ and $\phi_{\mathrm{syn}}$ depends on $\rho_{\mathrm{syn}}(\sigma - \sigma_{\mathrm{on}})$, so the rescaled system is identical in the original variables.

## Sources

- M. Krupa, A. Vidal, F. Clément, "A network model of the periodic synchronization process in the dynamics of calcium concentration in GnRH neurons", *Journal of Mathematical Neuroscience* (2013), Section 4 (Network Model), Proposition 1 with Eqs. (10)–(12), <https://doi.org/10.1186/2190-8567-3-4> (PMC3652785).
