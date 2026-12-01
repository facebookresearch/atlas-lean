# Two-population phase model of the SCN

This phase-oscillator model of the suprachiasmatic nucleus divides the clock neurons into a ventral cluster, which receives light, and a dorsal cluster, which does not; the clusters are coupled within and between themselves by Kuramoto-type sine coupling, and each neuron has its own natural frequency and noise.

**Definition.** Let $\phi_k^v$ ($k=1,\dots,M_v$) and $\phi_k^d$ ($k=1,\dots,M_d$) be the phases of the ventral and dorsal oscillators, with natural frequencies $\omega_k^v$, $\omega_k^d$. With coupling strengths $K_{vv},K_{dv},K_{dd},K_{vd}$, where $K_{\mathrm{from},\mathrm{to}}$ is the strength from one cluster to the other, and a noise intensity $D\ge0$, the model in the absence of light pulses is

$$\frac{d\phi_k^v}{dt}=\omega_k^v+\frac{K_{vv}}{M_v}\sum_{j=1}^{M_v}\sin(\phi_j^v-\phi_k^v)+\frac{K_{dv}}{M_d}\sum_{j=1}^{M_d}\sin(\phi_j^d-\phi_k^v)+\sqrt D\,\eta_k^v(t),$$

$$\frac{d\phi_k^d}{dt}=\omega_k^d+\frac{K_{dd}}{M_d}\sum_{j=1}^{M_d}\sin(\phi_j^d-\phi_k^d)+\frac{K_{vd}}{M_v}\sum_{j=1}^{M_v}\sin(\phi_j^v-\phi_k^d)+\sqrt D\,\eta_k^d(t),$$

where the $\eta_k$ are independent white noises, $\langle\eta_k(t)\rangle=0$ and $\langle\eta_k(t)\eta_l(s)\rangle=2\delta_{kl}\delta(t-s)$. The natural frequencies of each cluster follow a Cauchy (Lorentzian) distribution

$$g^{v,d}(\omega)=\frac1\pi\,\frac{\hat\gamma}{(\omega-\omega_0^{v,d})^2+\hat\gamma^2}$$

with locations (medians) $\omega_0^v,\omega_0^d$ and scale $\hat\gamma>0$, and $q=M_v/(M_v+M_d)$ is the fraction of light-sensing oscillators. The source calls $\omega_0^{v,d}$ the mean frequencies, but the Cauchy distribution has no finite mean. This page takes $M_v,M_d$ to be positive integers so that both population averages are defined. The Kuramoto order parameters of the clusters are $Z^v=\frac1{M_v}\sum_{j=1}^{M_v}e^{i\phi_j^v}=R^ve^{i\psi^v}$ and $Z^d=\frac1{M_d}\sum_{j=1}^{M_d}e^{i\phi_j^d}=R^de^{i\psi^d}$, whose modulus $R\in[0,1]$ measures synchrony and whose argument $\psi$, defined only when $R>0$, is the mean phase.

## Context

Seasonal day length enters through the inter-cluster couplings $K_{vd}$, $K_{dv}$, which set the phase difference between the clusters. In the continuum limit, the source uses the approximate $m^2$ closure $Z_m=|Z_1|^{m^2-m}Z_1^m$, equivalently $R_m=R_1^{m^2}$ and $\psi_m=m\psi_1$, to obtain a low-dimensional model for $R^v,R^d$ and the phase difference. The [Ott–Antonsen reduction](../../../../mathematical-neuroscience/ott-antonsen-ansatz-for-the-continuum-kuramoto-m/README.md) is a different exact reduction for the source's noise-free ($D=0$) Cauchy-frequency setting; the $m^2$ closure does not become that ansatz merely by setting $D=0$. The source's conclusions on collective phase response curves and seasonal light resetting are drawn from its approximate reduction and simulation.

## Depends on

None.

## Proof depends on

None.

## Expansion

This page is a definition. In the source's display (1b) the dorsal–dorsal coupling term is printed as $\sin(\phi_j^d-\phi_k^v)$; the source's own rewriting of the model in terms of order parameters, Eq. (4b), has $K_{dd}\,\mathrm{Im}[e^{-i\phi_k^d}Z^d]=\frac{K_{dd}}{M_d}\sum_j\sin(\phi_j^d-\phi_k^d)$, which is the term stated here. This page covers only part of the source's model: it omits the light-pulse term. The source adds to the ventral equation a term $\varepsilon Q(\phi_k^v)\delta(t')$ for a light pulse at time $t'$, acting on the ventral cluster only, with a small scale $\varepsilon$ and a microscopic phase response curve $Q$. As printed, $\delta(t')$ does not depend on $t$, and the source does not say how it is to be read as an impulse in time, so the term is not stated here.

## Sources

- K. M. Hannay, D. B. Forger and V. Booth, "Seasonality and light phase-resetting in the mammalian circadian rhythm", *Scientific Reports* 10(1) (2020) 19506, <https://doi.org/10.1038/s41598-020-74002-2>; open-access published text read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC7658258/>: Results, "Formulation of the model", "Circadian model", Eqs (1a)–(1b), the noise and coupling conventions, Eq (2) and the fraction $q$; "Macroscopic model", Eqs (3)–(4) (order parameters and the rewritten model) and the $m^2$ ansatz; displays read in the article's LaTeX/MathML.
