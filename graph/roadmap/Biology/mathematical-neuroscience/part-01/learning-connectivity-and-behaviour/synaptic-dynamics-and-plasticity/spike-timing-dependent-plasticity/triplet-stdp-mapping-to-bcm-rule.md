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
- [All-to-all detector traces for triplet STDP](all-to-all-triplet-stdp-traces.md)
- [Weight jumps in all-to-all triplet STDP](triplet-stdp-weight-updates.md)

## Proof depends on

- [Kempter–Gerstner–van Hemmen averaged STDP weight equation](kempter-gerstner-van-hemmen-averaged-stdp-equation.md)
- [Bienenstock–Cooper–Munro (BCM) sliding-threshold plasticity model](../rate-based-plasticity-rules/bcm-sliding-threshold-plasticity-model.md)

## Expansion

1. For independent stationary Poisson spike trains of rates $\rho_1=\rho_{\mathrm{pre}}$ and $\rho_2=\rho_{\mathrm{post}}$, prove the stationary left-limit moments $\mathbb{E}[r_1(t^-)]=\rho_1\tau_+$, $\mathbb{E}[o_1(t^-)]=\rho_2\tau_-$, and $\mathbb{E}[r_1(t^-)o_2(t^-)]=\rho_1\rho_2\tau_+\tau_y$. Justify by Poisson arrivals see time averages (PASTA) why the triggering spikes sample the corresponding left-limit expectations, excluding the current postsynaptic spike from $o_2(t^-)$. 
2. Derive the full all-to-all rate equation stated in Eq. (6), including the two-pre, one-post depression contribution, with either order of the earlier two spikes, $-A_3^-\tau_-\tau_x\rho_{\mathrm{pre}}^2\rho_{\mathrm{post}}$. For [nearest-spike detector traces](nearest-spike-triplet-stdp-traces.md), determine when resetting changes the quadratic postsynaptic-rate coefficient, distinguishing the exact rate law from its low-rate expansion.
3. Couple the sliding-amplitude triplet dynamics to the two-input BCM stability analysis with both detector and homeostatic time constants finite. The adiabatic fixed-point analysis does not establish stability for this coupled system.

## Sources

- J.-P. Pfister and W. Gerstner, "Triplets of spikes in a model of spike timing-dependent plasticity," *Journal of Neuroscience* 26(38) (2006), 9673–9682, Eq. (6) and the section "Triplet learning rule can be mapped to the BCM learning rule". <https://doi.org/10.1523/JNEUROSCI.1425-06.2006>
- W. Gerstner, W. M. Kistler, R. Naud, and L. Paninski, *Neuronal Dynamics*, Cambridge University Press, 2014, Ch. 19, §19.2.3. <https://doi.org/10.1017/CBO9781107447615>
