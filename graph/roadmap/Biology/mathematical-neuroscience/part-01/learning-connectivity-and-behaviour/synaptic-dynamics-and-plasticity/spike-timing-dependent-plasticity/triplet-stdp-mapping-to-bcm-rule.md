# Mapping of triplet STDP to the BCM synaptic modification rule

For uncorrelated Poisson pre- and postsynaptic spike trains, the minimal Pfister–Gerstner triplet STDP rule averages to a rate-based weight drift quadratic in the postsynaptic firing rate, reproducing the BCM potentiation–depression crossover and sliding threshold.

**Theorem.** Augment pair-based STDP ($A_2^+ \ge 0, A_2^- > 0, \tau_+ > 0, \tau_- > 0$) with a post–pre–post triplet potentiation term of amplitude $A_3^+ > 0$ governed by a slow postsynaptic detector trace with decay time constant $\tau_y > 0$ (evaluated immediately before each postsynaptic spike). Under independent stationary Poisson presynaptic and postsynaptic spike trains with constant rates $\rho_{\mathrm{pre}} > 0$ and $\rho_{\mathrm{post}} > 0$, the expected rate of synaptic weight change satisfies

$$
\mathbb{E}[\dot{w}] = \rho_{\mathrm{pre}}\,\rho_{\mathrm{post}}\bigl[(A_2^+\tau_+ - A_2^-\tau_-) + A_3^+\tau_+\tau_y\,\rho_{\mathrm{post}}\bigr].
$$

Whenever $A_2^-\tau_- > A_2^+\tau_+$, this matches the quadratic BCM modification function $\phi(\rho, \theta_M) \propto \rho(\rho - \theta_M)$ at $\rho = \rho_{\mathrm{post}}$ with positive crossover threshold

$$
\theta_M = \frac{A_2^-\tau_- - A_2^+\tau_+}{A_3^+\tau_+\tau_y} > 0.
$$

Moreover, when $A_2^+ = 0$ and the depression amplitude adapts homeostatically as $A_2^- \to A_2^- \langle \rho_{\mathrm{post}}^p \rangle / \rho_0^p$, where $\langle \rho_{\mathrm{post}}^p \rangle$ is the running mean of $\rho_{\mathrm{post}}^p$ ($p > 1$, canonically $p = 2$), the crossover threshold becomes $\theta_M = \langle \rho_{\mathrm{post}}^p \rangle A_2^- \tau_- / (\rho_0^p A_3^+ \tau_+ \tau_y)$ and slides with the running mean of $\rho_{\mathrm{post}}^p$, as in the BCM model.

## Depends on

- [Kempter–Gerstner–van Hemmen averaged STDP weight equation](kempter-gerstner-van-hemmen-averaged-stdp-equation.md)
- [Bienenstock–Cooper–Munro (BCM) sliding-threshold plasticity model](../rate-based-plasticity-rules/bcm-sliding-threshold-plasticity-model.md)

## Proof depends on

- [Kempter–Gerstner–van Hemmen averaged STDP weight equation](kempter-gerstner-van-hemmen-averaged-stdp-equation.md)
- [Bienenstock–Cooper–Munro (BCM) sliding-threshold plasticity model](../rate-based-plasticity-rules/bcm-sliding-threshold-plasticity-model.md)

## Expansion

1. Define the minimal all-to-all triplet STDP detector traces $r_1, o_1, o_2$ and their jump-decay dynamics at presynaptic and postsynaptic spikes.
2. Compute the stationary expectations $\mathbb{E}[r_1(t^-)] = \rho_{\mathrm{pre}}\tau_+$, $\mathbb{E}[o_1(t^-)] = \rho_{\mathrm{post}}\tau_-$, and $\mathbb{E}[r_1(t^-)o_2(t^-)] = \rho_1\rho_2\tau_+\tau_y$ (writing $\rho_1 = \rho_{\mathrm{pre}}, \rho_2 = \rho_{\mathrm{post}}$) using the PASTA property of independent Poisson processes and left-limit evaluation of $o_2$ prior to the triggering postsynaptic spike.
3. Derive the general full-triplet rate equation including pre–post–pre depression ($A_3^- \tau_- \tau_x \rho_{\mathrm{pre}}$) and establish conditions under which nearest-neighbor pairing alters the quadratic coefficient.
4. Couple the sliding-amplitude triplet rule to the two-input BCM stability analysis under finite trace and homeostasis timescales.

## Sources

- J.-P. Pfister and W. Gerstner, "Triplets of spikes in a model of spike timing-dependent plasticity," *Journal of Neuroscience* 26(38) (2006), 9673–9682, Eq. (6) and the section "Triplet learning rule can be mapped to the BCM learning rule". <https://doi.org/10.1523/JNEUROSCI.1425-06.2006>
- W. Gerstner, W. M. Kistler, R. Naud, and L. Paninski, *Neuronal Dynamics*, Cambridge University Press, 2014, Ch. 19, §19.2.3. <https://doi.org/10.1017/CBO9781107447615>
