# Equilibria of a threshold-delay COVID-19 model

This page concerns the equilibria of a COVID-19 transmission model with demography and a state-dependent threshold-type delay. It asks which equilibria exist, and how many endemic equilibria there are, depending on the control reproduction number and on how the delay varies with infection prevalence.

**Model.** Susceptible $S$, asymptomatic infectious $A$ and unreported symptomatic $I_u$ individuals in a population of size $N$ with recruitment $\pi_S$, natural death rate $d_S$, transmission rate $\alpha$, exit rate $\delta$ from $A$, progression rate $\delta_1$ from $A$ to $I_u$, recovery rate $\mu$ and disease death rate $d$ evolve by

$$
\begin{aligned}
S'(t)&=\pi_S-\alpha S(t)\bigl(A(t)+I_u(t)\bigr)/N-d_SS(t),\\
A'(t)&=\alpha e^{-\eta\,\sigma(t)}S(t-\sigma(t))\bigl(A(t-\sigma(t))+I_u(t-\sigma(t))\bigr)/N-(\delta+d_S)A(t),\\
I_u'(t)&=\delta_1A(t)-(\mu+d+d_S)I_u(t),
\end{aligned}
$$

with state-dependent delay $\sigma(t)=\tau\bigl(A(t)+I_u(t)\bigr)$ for a smooth threshold-delay function $\tau\ge0$, and $e^{-\eta\sigma}$ the probability of surviving the delay period, where $\eta$ is the death rate of exposed individuals during that period.

**Equilibria.** The disease-free equilibrium is the equilibrium with $A=I_u=0$, and an endemic equilibrium $(\tilde S,\tilde A,\tilde I_u)$ is an equilibrium with $\tilde A>0$. Writing $k=(\mu+d+\delta_1+d_S)/(\mu+d+d_S)$ and $\nu(y)=\tau(ky)$, an endemic equilibrium satisfies $\tilde I_u=\delta_1\tilde A/(\mu+d+d_S)$, $\tilde S=\pi_S/(\alpha k\tilde A/N+d_S)$ and $\chi(\tilde A)=\kappa$, where

$$
\chi(y)=\frac{\pi_S\,\alpha\,e^{-\eta\nu(y)}\,(\mu+d+\delta_1+d_S)}{\alpha k y/N+d_S}, \qquad \chi(0)=R_c\,\kappa .
$$

Here $\kappa=N(\delta+d_S)(\mu+d+d_S)>0$ is a constant independent of $y$, so that $\chi(\tilde A)=\kappa$ is the equilibrium equation $\alpha e^{-\eta\nu(\tilde A)}\tilde S(\mu+d+\delta_1+d_S)/N=(\delta+d_S)(\mu+d+d_S)$ of the $A$-equation. The control reproduction number $R_c=\chi(0)/\kappa$ is

$$
R_c=\frac{\alpha e^{-\eta\tau(0)}\,\pi_S\,(\mu+d+\delta_1+d_S)}{N\,d_S\,(\delta+d_S)(\mu+d+d_S)},
$$

which is proportional to $\alpha e^{-\eta\tau(0)}$. Also $\chi(y)\to0$ as $y\to\infty$, and $\chi'(y)$ has the sign of $-W(y)$ with $W(y)=\eta\nu'(y)\bigl(\alpha ky/N+d_S\bigr)+\alpha k/N$.

**Proposition.** The disease-free equilibrium $\bar E=(\pi_S/d_S,0,0)$ always exists. If $W>0$ (so $\chi$ is strictly decreasing), there is no endemic equilibrium for $R_c\le1$ and exactly one for $R_c>1$. If $R_c<1$ but $\chi(A^*)>\kappa$ for some $A^*>0$, there are at least two endemic equilibria. If $R_c\le1$ and $\chi<\kappa$ everywhere, there is none.

## Expansion

Endemic equilibria are the intersections of the curve $\chi$ with the horizontal level $\kappa$. Since $\chi(0)=R_c\kappa$ and $\chi\to0$, a decreasing $\chi$ crosses $\kappa$ once exactly when $R_c>1$. When the threshold delay $\tau$ decreases fast enough with infection prevalence ($\nu'<0$ large, making $W<0$ on an interval), $e^{-\eta\nu(y)}$ grows with $y$ and $\chi$ can exceed $\kappa$ at intermediate $y$ although $\chi(0)<\kappa$. Then $\chi=\kappa$ has two roots $A^m<A^M$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Sources

- R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite to infinite-dimensional epidemic models for COVID-19", arXiv:2012.05998 (2020), section "COVID-19 model with threshold-type delay", Proposition prop:Equilib, <https://doi.org/10.48550/arXiv.2012.05998>.
