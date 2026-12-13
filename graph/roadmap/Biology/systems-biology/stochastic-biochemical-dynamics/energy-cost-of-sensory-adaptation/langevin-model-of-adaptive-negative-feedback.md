# Langevin model of adaptive negative feedback

**Model.** The variables are an output activity $a$ and a slower negative control element $m$, driven by a stimulus $s$ with target activity $a_0$. The dynamics are the Langevin equations

$$\dot a = F_a(a, m, s) + \eta_a(t), \qquad \dot m = F_m(a, m) + \eta_m(t),$$

where the source takes the noises $\eta_a, \eta_m$ to be white with strengths $2\Delta_a$ and $2\Delta_m$, and

$$F_a(a, m, s) = -\omega_a\,[a - G(s, m)], \qquad F_m(a, m) = -\omega_m (a - a_0)\,\bigl[\beta - (1 - \beta)\, C\, \partial_m G(s, m)\bigr].$$

Here $\omega_a$ is the fast response rate and $\omega_m \ll \omega_a$ the adaptation rate, $a_0$ is a constant, $\beta$ is a real parameter, and $C = \Delta_m \omega_a / (\Delta_a \omega_m)$. The mean activity $G(s, m)$ is differentiable, with $\partial_m G > 0$ and $\partial_s G < 0$.

**Conventions of this page.** In addition to the source's description, this page takes the stimulus $s$ fixed, $G(s, \cdot)$ twice continuously differentiable, $\omega_a, \omega_m, \Delta_a, \Delta_m > 0$, and $\eta_a, \eta_m$ independent Gaussian white noises with $\langle \eta_i(t)\, \eta_j(t') \rangle = 2\Delta_i\, \delta_{ij}\, \delta(t - t')$ for $i, j \in \{a, m\}$. These are input conventions of the page, not statements of the source.

 Whenever some $m^*$ satisfies $G(s, m^*) = a_0$, the point $(a_0, m^*)$ is the adapted state.

**Probability density and dissipation.** The phase-space density $P(a, m, t)$ is governed by the source's Fokker–Planck equation, which this page takes as the defining equation for $P$: $\partial_t P = -\partial_m J_m - \partial_a J_a$ with currents $J_a = F_a P - \Delta_a \partial_a P$ and $J_m = F_m P - \Delta_m \partial_m P$. The source's energy dissipation rate, in units of $k T_{\mathrm{eff}}$, is

$$\dot W = \iint \left[ \frac{J_a^2}{\Delta_a P} + \frac{J_m^2}{\Delta_m P} \right] da\, dm,$$

Here $P^{(s)}(a, m)$ denotes a stationary phase-space density; this page uses $\dot W$ only for a stationary, normalized density $P = P^{(s)} > 0$ for which the integral is finite. The average activity is $\langle a \rangle = \iint a P \, da\, dm$, and the relative adaptation error is $\varepsilon = |1 - \langle a \rangle / a_0|$, for $a_0 \ne 0$.

## Remarks

Background from the source, not part of the definition.

For $\beta = 0$ the source calls the model an equilibrium model: the drift then satisfies the detailed-balance condition $\Delta_m\, \partial_m F_a = \Delta_a\, \partial_a F_m$. For $\beta \ne 0$ the source calls the model nonequilibrium. For $\beta = 1$, $F_m = -\omega_m (a - a_0)$.

The adapted state $(a_0, m^*)$ is a steady state of the noise-free dynamics for every $\beta$.

The source obtains this rate from the entropy production rate and evaluates it at the steady-state density of the adapted state.

**A specific realization.** In its Methods, the source specifies a realization of the model: it takes $G(s, m) = 1/[1 + (s/K_d(m))^H]$ with $K_d(m) = K_0 e^{2m}$, $K_0 = 1$ and $H = 1$, and solves the Fokker–Planck equation on $0 \le a \le 1$, $0 \le m \le 4$ with the no-flux boundary conditions $J_m = 0$ at $m = 0, 4$ and $J_a = 0$ at $a = 0, 1$, with $\omega_m = 5$, $\omega_a = 50$ and $a_0 = 0.5$. The noise levels it quotes for this realization are not stated here. This domain and boundary convention belong to that realization, not to the model above.

The source's energy–speed–accuracy relation, its equation (7), is obtained for $\beta = 1$ by an approximate separation of the fast and slow variables, and is checked numerically in a detailed chemoreceptor model and against experiments; it is not stated here.

## Depends on

None.

## Proof depends on

None.

## Sources

- Ganhui Lan, Pablo Sartori, Silke Neumann, Victor Sourjik and Yuhai Tu, "The energy–speed–accuracy trade-off in sensory adaptation", *Nature Physics* 8(5) (2012), 422–428, <https://doi.org/10.1038/nphys2276>. Cited from the authors' manuscript in PubMed Central (PMC3378065), whose header identifies the final edited publication: equations (1)–(6), the definitions of $\langle a \rangle$ and $\varepsilon$ and the text between them, and the Methods section "A specific case of G(s, m)".
