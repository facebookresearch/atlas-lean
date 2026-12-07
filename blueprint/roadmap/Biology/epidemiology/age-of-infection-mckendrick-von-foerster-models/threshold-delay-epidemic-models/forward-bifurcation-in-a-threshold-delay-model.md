# Forward bifurcation in a threshold-delay model

This page concerns the endemic equilibrium of a COVID-19 transmission model with demography and a state-dependent threshold-type delay. It asks what happens when the control reproduction number passes through 1 and the delay does not shorten too fast as infection prevalence grows.

**Model.** Susceptible $S$, asymptomatic infectious $A$ and unreported symptomatic $I_u$ individuals in a population of size $N$ with recruitment $\pi_S$, natural death rate $d_S$, transmission rate $\alpha$, exit rate $\delta$ from $A$, progression rate $\delta_1$ from $A$ to $I_u$, recovery rate $\mu$ and disease death rate $d$ evolve by

$$
\begin{aligned}
S'(t)&=\pi_S-\alpha S(t)\bigl(A(t)+I_u(t)\bigr)/N-d_SS(t),\\
A'(t)&=\alpha e^{-\eta\,\sigma(t)}S(t-\sigma(t))\bigl(A(t-\sigma(t))+I_u(t-\sigma(t))\bigr)/N-(\delta+d_S)A(t),\\
I_u'(t)&=\delta_1A(t)-(\mu+d+d_S)I_u(t),
\end{aligned}
$$

with state-dependent delay $\sigma(t)=\tau\bigl(A(t)+I_u(t)\bigr)$ for a smooth threshold-delay function $\tau\ge0$, and $e^{-\eta\sigma}$ the probability of surviving the delay period, where $\eta$ is the death rate of exposed individuals during that period.

**Endemic equilibria.** Write $k=(\mu+d+\delta_1+d_S)/(\mu+d+d_S)$ and $\nu(y)=\tau(ky)$. An endemic equilibrium $(\tilde S,\tilde A,\tilde I_u)$ is an equilibrium with $\tilde A>0$. It satisfies $\tilde I_u=\delta_1\tilde A/(\mu+d+d_S)$, $\tilde S=\pi_S/(\alpha k\tilde A/N+d_S)$ and $\alpha e^{-\eta\nu(\tilde A)}\tilde S(\mu+d+\delta_1+d_S)/N=(\delta+d_S)(\mu+d+d_S)$. Let $W(y)=\eta\nu'(y)\bigl(\alpha ky/N+d_S\bigr)+\alpha k/N$. The control reproduction number is

$$
R_c=\frac{\alpha e^{-\eta\tau(0)}\,\pi_S\,(\mu+d+\delta_1+d_S)}{N\,d_S\,(\delta+d_S)(\mu+d+d_S)},
$$

which is proportional to $\alpha e^{-\eta\tau(0)}$.

**Theorem.** If $W(\tilde A)>0$, a forward transcritical bifurcation occurs at $R_c=1$: for $R_c>1$ near $1$ the unique endemic equilibrium is locally asymptotically stable.

## Expansion

Linearization of the state-dependent delay system at an equilibrium reduces to a constant-delay characteristic equation with delay $\tau$ evaluated at the equilibrium plus a correction from $\tau'$, from which the stability claims follow.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Equilibria of a threshold-delay COVID-19 model](equilibria-of-a-threshold-delay-covid-19-model.md)

## Proof depends on

- [Equilibria of a threshold-delay COVID-19 model](equilibria-of-a-threshold-delay-covid-19-model.md)

## Sources

- R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite to infinite-dimensional epidemic models for COVID-19", arXiv:2012.05998 (2020), section "COVID-19 model with threshold-type delay", Theorem thmtransbif-1, <https://doi.org/10.48550/arXiv.2012.05998>.
