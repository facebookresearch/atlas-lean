# Backward bifurcation in a threshold-delay model

This page concerns the bifurcation at control reproduction number 1 in a COVID-19 transmission model with demography and a state-dependent threshold-type delay, when the delay shortens quickly as infection prevalence grows. It asks whether lowering the control reproduction number below 1 is enough to end the epidemic.

**Model.** Susceptible $S$, asymptomatic infectious $A$ and unreported symptomatic $I_u$ individuals in a population of size $N$ with recruitment $\pi_S$, natural death rate $d_S$, transmission rate $\alpha$, exit rate $\delta$ from $A$, progression rate $\delta_1$ from $A$ to $I_u$, recovery rate $\mu$ and disease death rate $d$ evolve by

$$
\begin{aligned}
S'(t)&=\pi_S-\alpha S(t)\bigl(A(t)+I_u(t)\bigr)/N-d_SS(t),\\
A'(t)&=\alpha e^{-\eta\,\sigma(t)}S(t-\sigma(t))\bigl(A(t-\sigma(t))+I_u(t-\sigma(t))\bigr)/N-(\delta+d_S)A(t),\\
I_u'(t)&=\delta_1A(t)-(\mu+d+d_S)I_u(t),
\end{aligned}
$$

with state-dependent delay $\sigma(t)=\tau\bigl(A_t+I_{u,t}\bigr)$, and $e^{-\eta\sigma(t)}$ the probability of surviving the delay period, where $\eta$ is the death rate of exposed individuals during that period. Here $A_t+I_{u,t}$ is the history of the infectious individuals, the function $\xi\mapsto A(t+\xi)+I_u(t+\xi)$ on $[-\tau^\infty,0]$, and the threshold delay $\tau:C\to[0,\infty)$ is a decreasing, continuously differentiable map on the space $C=C\bigl([-\tau^\infty,0],[0,\infty)\bigr)$ of continuous nonnegative functions, with $\tau^\infty=\max_{\phi\in C}\tau(\phi)$.

**Threshold condition.** An exposed individual becomes infectious when its within-host viral load reaches the threshold $Q$, the minimal viral load needed for infection. Let $c$ be the viral load per contact, $r$ the internal growth rate of the virus, and $G(x)=bcx/(hx+1)$ for $x\ge0$ the additive viral load due to multiple exposures to infectious individuals, where $b$ is the number of effective contacts between an exposed and infectious individuals and $h$ is an adjustable parameter measuring how soon saturation occurs (denoted $k$ in the source). The delay is governed by

$$
\Psi(t)=c\,e^{r\tau(A_t+I_{u,t})}+\int_{-\tau(A_t+I_{u,t})}^{0}e^{-vr}\,G\bigl(A(t+v)+I_u(t+v)\bigr)\,dv-Q=0,
$$

and $\tau(0)=\frac1r\ln(Q/c)$. For a number $y\ge0$ write $\tau(y)$ for the value of $\tau$ at the constant history equal to $y$; solving $\Psi=0$ for constant histories gives $\tau(y)=\frac1r\ln\frac{rQ+G(y)}{cr+G(y)}$. Equilibria have constant histories, so only this restriction enters the equilibrium equations.

**Equilibria.** The disease-free equilibrium is $\bar E=(\pi_S/d_S,0,0)$, and an endemic equilibrium $(\tilde S,\tilde A,\tilde I_u)$ is an equilibrium with $\tilde A>0$. Writing $k=(\mu+d+\delta_1+d_S)/(\mu+d+d_S)$, so that $\tilde A+\tilde I_u=k\tilde A$, and $\nu(y)=\tau(ky)$, an endemic equilibrium satisfies $\tilde I_u=\delta_1\tilde A/(\mu+d+d_S)$, $\tilde S=\pi_S/(\alpha k\tilde A/N+d_S)$ and $\chi(\tilde A)=\kappa$, where

$$
\chi(y)=\frac{\pi_S\,\alpha\,e^{-\eta\nu(y)}\,(\mu+d+\delta_1+d_S)}{\alpha k y/N+d_S}, \qquad \chi(0)=R_c\,\kappa .
$$

Here $\kappa=N(\delta+d_S)(\mu+d+d_S)>0$ is a constant independent of $y$, so that $\chi(\tilde A)=\kappa$ is the equilibrium equation $\alpha e^{-\eta\nu(\tilde A)}\tilde S(\mu+d+\delta_1+d_S)/N=(\delta+d_S)(\mu+d+d_S)$ of the $A$-equation. The control reproduction number $R_c=\chi(0)/\kappa$ is

$$
R_c=\frac{\alpha e^{-\eta\tau(0)}\,\pi_S\,(\mu+d+\delta_1+d_S)}{N\,d_S\,(\delta+d_S)(\mu+d+d_S)},
$$

which is proportional to $\alpha e^{-\eta\tau(0)}$. Also $\chi(y)\to0$ as $y\to\infty$, and $\chi'(y)$ has the sign of $-W(y)$ with $W(y)=\eta\nu'(y)\bigl(\alpha ky/N+d_S\bigr)+\alpha k/N$.

**Theorem.** Assume case (iii) of the equilibrium proposition holds, that is, $\chi$ rises above $\kappa$ while $R_c<1$: $\chi(A^*)>\kappa$ for some $A^*>0$. Then the system undergoes a **backward bifurcation** at $R_c=1$: for $R_c<1$ near $1$ the disease-free equilibrium coexists with a locally asymptotically stable endemic equilibrium and an unstable one, so reducing $R_c$ just below $1$ (for instance by partially lifting lockdown and then tightening it) need not eliminate the epidemic.

## Expansion

Endemic equilibria are the intersections of the curve $\chi$ with the horizontal level $\kappa$. When the threshold delay $\tau$ decreases fast enough with infection prevalence ($\nu'<0$ large, making $W<0$ on an interval), $e^{-\eta\nu(y)}$ grows with $y$ and $\chi$ can exceed $\kappa$ at intermediate $y$ although $\chi(0)<\kappa$. Then $\chi=\kappa$ has two roots $A^m<A^M$, the smaller unstable and the larger stable, which is the backward-bifurcation picture. Linearization of the state-dependent delay system at an equilibrium reduces to a constant-delay characteristic equation with delay $\tau$ evaluated at the equilibrium plus a correction from $\tau'$, from which the stability claims follow.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Equilibria of a threshold-delay COVID-19 model](equilibria-of-a-threshold-delay-covid-19-model.md)

## Proof depends on

- [Equilibria of a threshold-delay COVID-19 model](equilibria-of-a-threshold-delay-covid-19-model.md)
- [Stability of the DFE in a threshold-delay model](stability-of-the-dfe-in-a-threshold-delay-model.md)
- [Forward bifurcation in a threshold-delay model](forward-bifurcation-in-a-threshold-delay-model.md)

## Sources

- R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite to infinite-dimensional epidemic models for COVID-19", arXiv:2012.05998 (2020), section "COVID-19 model with threshold-type delay", Theorem thm:backwbif, <https://doi.org/10.48550/arXiv.2012.05998>.
