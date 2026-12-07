# Stability of the DFE in a threshold-delay model

This page concerns the local stability of the disease-free equilibrium (DFE) of a COVID-19 transmission model with demography and a state-dependent threshold-type delay, and how that stability depends on the control reproduction number.

**Model.** Susceptible $S$, asymptomatic infectious $A$ and unreported symptomatic $I_u$ individuals in a population of size $N$ with recruitment $\pi_S$, natural death rate $d_S$, transmission rate $\alpha$, exit rate $\delta$ from $A$, progression rate $\delta_1$ from $A$ to $I_u$, recovery rate $\mu$ and disease death rate $d$ evolve by

$$
\begin{aligned}
S'(t)&=\pi_S-\alpha S(t)\bigl(A(t)+I_u(t)\bigr)/N-d_SS(t),\\
A'(t)&=\alpha e^{-\eta\,\sigma(t)}S(t-\sigma(t))\bigl(A(t-\sigma(t))+I_u(t-\sigma(t))\bigr)/N-(\delta+d_S)A(t),\\
I_u'(t)&=\delta_1A(t)-(\mu+d+d_S)I_u(t),
\end{aligned}
$$

with state-dependent delay $\sigma(t)=\tau\bigl(A(t)+I_u(t)\bigr)$ for a smooth threshold-delay function $\tau\ge0$, and $e^{-\eta\sigma}$ the probability of surviving the delay period, where $\eta$ is the death rate of exposed individuals during that period.

The disease-free equilibrium is $\bar E=(\pi_S/d_S,0,0)$, the equilibrium with no infection. The control reproduction number is

$$
R_c=\frac{\alpha e^{-\eta\tau(0)}\,\pi_S\,(\mu+d+\delta_1+d_S)}{N\,d_S\,(\delta+d_S)(\mu+d+d_S)},
$$

which is proportional to $\alpha e^{-\eta\tau(0)}$, where $\tau(0)$ is the threshold delay when no one is infectious.

**Theorem.** $\bar E$ is locally asymptotically stable for $R_c<1$ and unstable for $R_c>1$.

## Expansion

Linearization of the state-dependent delay system at an equilibrium reduces to a constant-delay characteristic equation with delay $\tau$ evaluated at the equilibrium plus a correction from $\tau'$, from which the stability claims follow.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Sources

- R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite to infinite-dimensional epidemic models for COVID-19", arXiv:2012.05998 (2020), section "COVID-19 model with threshold-type delay", Theorem thmstabtss, <https://doi.org/10.48550/arXiv.2012.05998>.
