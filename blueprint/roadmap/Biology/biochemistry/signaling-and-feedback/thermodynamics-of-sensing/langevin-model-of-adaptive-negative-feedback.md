# Langevin model of adaptive negative feedback

**Model.** A stimulus $s$ drives an output activity $a$, and a slower control variable $m$ (in chemotaxis, receptor methylation) provides feedback toward a target activity $a_0$. Whether an adapted state is linearly stable depends on the feedback parameters, as stated below. The dynamics are the Langevin equations

$$\dot a = F_a(a, m, s) + \eta_a(t), \qquad \dot m = F_m(a, m) + \eta_m(t),$$

with independent Gaussian white noises $\eta_a, \eta_m$ of strengths $2\Delta_a$ and $2\Delta_m$, and

$$F_a(a, m, s) = -\omega_a\,[a - G(s, m)], \qquad F_m(a, m) = -\omega_m (a - a_0)\,\bigl[\beta - (1 - \beta)\, C\, \partial_m G(s, m)\bigr].$$

Here $\omega_a, \omega_m, \Delta_a, \Delta_m > 0$ are constants with $\omega_m \ll \omega_a$, $a_0$ is a constant target activity, $\beta$ is a real parameter, and $C = \Delta_m \omega_a / (\Delta_a \omega_m) > 0$. The mean activity $G(s, m)$ is differentiable, with $\partial_m G > 0$ and $\partial_s G < 0$. The generic model is written for real-valued $a$ and $m$ without a domain or boundary conditions; the results below are stated under exactly the hypotheses they name. For $\beta = 0$ the drift satisfies the source's detailed-balance condition $\Delta_m\, \partial_m F_a = \Delta_a\, \partial_a F_m$, a local (zero-curl) condition on the drift; the source calls this case an equilibrium model. For $\beta \ne 0$ the condition fails. The condition alone does not provide a normalizable stationary density on the unrestricted plane: for a bounded $G$ the drift need not confine $m$. For $\beta = 1$, $F_m = -\omega_m (a - a_0)$. Whenever some $m^*$ satisfies $G(s, m^*) = a_0$ (this is not automatic for every monotone $G$), the point $(a_0, m^*)$ is a steady state of the noise-free dynamics for every $\beta$; this is the adapted state.

**Numerical realization.** For its numerical results, the source fixes $G(s, m) = 1/[1 + (s/K_d(m))^H]$ with $K_d(m) = K_0 e^{2m}$, $K_0 = 1$ and $H = 1$, so that $G(s, m) = 1/(1 + s e^{-2m})$; for stimulus levels $s > 0$ this is well defined, with $\partial_m G > 0$ and $\partial_s G < 0$. It solves the Fokker–Planck equation below on $0 \le a \le 1$, $0 \le m \le 4$ with no-flux boundary conditions $J_m = 0$ at $m = 0, 4$ and $J_a = 0$ at $a = 0, 1$, and takes $\omega_m = 5$, $\omega_a = 50$, $\sigma_a^2 = \sigma_m^2 = 10^{-2}$ (in the source's notation $\sigma_a^2 = \Delta_a / \omega_a$) and $a_0 = 0.5$. This domain and boundary convention belong to that realization, not to the generic model.

**Dissipation and error.** The probability density $P(a, m, t)$ obeys the Fokker–Planck equation $\partial_t P = -\partial_m J_m - \partial_a J_a$ with currents $J_a = F_a P - \Delta_a \partial_a P$ and $J_m = F_m P - \Delta_m \partial_m P$. The source evaluates dissipation and error at a stationary density $P^{(s)}(a, m)$; in its numerical realization this is a stationary solution on the bounded rectangle with the no-flux conditions above. No global stationary probability density is asserted for the generic model. For a stationary, normalized density $P = P^{(s)} > 0$ for which the integrals are finite, the source's energy dissipation rate is

$$\dot W = \iint \left[ \frac{J_a^2}{\Delta_a P} + \frac{J_m^2}{\Delta_m P} \right] da\, dm.$$

The source interprets $\dot W$, in units of $k T_{\mathrm{eff}}$, as the rate of heat dissipation into the environment. It obtains $\dot W$ from the entropy production rate, with the derivation in its supplementary information. The identification with steady heat dissipation is made for the stationary density only, not for a general time-dependent $P(a, m, t)$. The relative adaptation error is $\varepsilon = |1 - \langle a \rangle / a_0|$, with $\langle a \rangle = \iint a P \, da\, dm$ under the stationary density and $a_0 \ne 0$.

For $\beta = 1$ the source approximates the stationary density by separating the fast variable $a$ from the slow variable $m$ (using $\omega_a \gg \omega_m$), and from it derives the approximate energy–speed–accuracy relation $\dot W \approx (c_0 \sigma_a^2)\, \omega_m \ln(\varepsilon_0 / \varepsilon)$, with $\sigma_a^2 = \Delta_a / \omega_a$ and constants $c_0, \varepsilon_0$; this displayed approximation is considered only for $\varepsilon>0$ and $\varepsilon_0>0$, where its logarithm is defined. It then checks the relation numerically in a detailed chemoreceptor model and compares it with experiments on starving cells. These are approximations and numerical or experimental findings, not theorems.

## Depends on

None.

## Proof depends on

None.

## Sources

- Ganhui Lan, Pablo Sartori, Silke Neumann, Victor Sourjik and Yuhai Tu, "The energy–speed–accuracy trade-off in sensory adaptation", *Nature Physics* 8(5) (2012), 422–428, <https://doi.org/10.1038/nphys2276>. Read in the authors' accepted manuscript in PubMed Central (PMC3378065, NIHMS359045), not the publisher's version of record: equations (1)–(7) and the definition of $\varepsilon$.
