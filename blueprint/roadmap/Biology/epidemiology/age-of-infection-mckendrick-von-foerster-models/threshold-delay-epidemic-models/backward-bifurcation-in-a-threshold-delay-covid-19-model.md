# Stability of the equilibria of a state-dependent threshold-delay COVID-19 model

**Model.** Susceptible $S$, asymptomatic infectious $A$ and unreported symptomatic $I_u$ individuals in a population of size $N$ with recruitment $\pi_S$, natural death rate $d_S$, transmission rate $\alpha$, exit rate $\delta$ from $A$, progression rate $\delta_1$ from $A$ to $I_u$, recovery rate $\mu$ and disease death rate $d$ evolve by

$$
\begin{aligned}
S'(t)&=\pi_S-\alpha S(t)\bigl(A(t)+I_u(t)\bigr)/N-d_SS(t),\\
A'(t)&=\alpha e^{-\eta\,\sigma(t)}S(t-\sigma(t))\bigl(A(t-\sigma(t))+I_u(t-\sigma(t))\bigr)/N-(\delta+d_S)A(t),\\
I_u'(t)&=\delta_1A(t)-(\mu+d+d_S)I_u(t),
\end{aligned}
$$

with state-dependent delay $\sigma(t)=\tau\bigl(A(t)+I_u(t)\bigr)$ for a continuously differentiable threshold-delay function $\tau\ge0$, and $e^{-\eta\sigma}$ the probability of surviving the delay period. Here $\pi_S,d_S,\alpha,N>0$ and $\delta,\delta_1,\mu,d,\eta\ge0$. A solution is continuous on $\mathbb R$, its values on $(-\infty,0]$ are its history, and it satisfies the system at every $t\ge0$, with right derivatives; an equilibrium is stable, or locally asymptotically stable, with respect to the histories that stay close to it on $(-\infty,0]$. An equilibrium $(\tilde S,\tilde A,\tilde I_u)$ is endemic if $\tilde A>0$. The disease-free equilibrium is $\bar E=(\pi_S/d_S,0,0)$, and the control reproduction number is

$$
R_c=\frac{\pi_S\,\alpha\,e^{-\eta\tau(0)}}{N\,d_S}\left(\frac{1}{\delta+d_S}+\frac{\delta_1}{(\delta+d_S)(\mu+d+d_S)}\right).
$$

Writing $k=(\mu+d+\delta_1+d_S)/(\mu+d+d_S)$ and $\nu(y)=\tau(ky)$, an endemic equilibrium satisfies $\tilde I_u=\delta_1\tilde A/(\mu+d+d_S)$, $\tilde S=\pi_S/(\alpha k\tilde A/N+d_S)$ and $\chi(\tilde A)=\kappa$, where

$$
\chi(y)=\frac{\pi_S\,\alpha\,e^{-\eta\nu(y)}\,(\mu+d+\delta_1+d_S)}{\alpha k y/N+d_S}, \qquad \chi(0)=R_c\,\kappa ,
$$

and $\kappa>0$ is a constant independent of $y$. For $y\ge0$, $\chi'(y)$ has the sign of $-W(y)$ with $W(y)=\eta\nu'(y)\bigl(\alpha ky/N+d_S\bigr)+\alpha k/N$.

**Theorem.**

1. $\bar E$ is locally asymptotically stable if $R_c<1$ and unstable if $R_c>1$.
2. Every endemic equilibrium $(\tilde S,\tilde A,\tilde I_u)$ with $W(\tilde A)<0$, that is, at which $\chi$ increases, is unstable.
3. (Forward transcritical bifurcation.) If $R_c=1$ and $W(y)>0$ for every $y>0$, there is $\varepsilon>0$ such that, for every transmission rate $a$ with $\alpha<a<\alpha+\varepsilon$, every endemic equilibrium of the model with $a$ in place of $\alpha$, whose control reproduction number is $a/\alpha>1$, is locally asymptotically stable.

## Expansion

Endemic equilibria are the intersections of the curve $\chi$ with the horizontal level $\kappa$. Since $\chi(0)=R_c\kappa$ and $\chi\to0$, a decreasing $\chi$ crosses $\kappa$ once exactly when $R_c>1$. When the threshold delay $\tau$ decreases fast enough with infection prevalence ($\nu'<0$ large, making $W<0$ on an interval), $e^{-\eta\nu(y)}$ grows with $y$ and $\chi$ can exceed $\kappa$ at intermediate $y$ although $\chi(0)<\kappa$; then $\chi=\kappa$ has at least two roots, and a root at which $\chi$ increases gives an unstable endemic equilibrium. Linearization of the state-dependent delay system at an equilibrium reduces to a constant-delay characteristic equation with delay $\tau$ evaluated at the equilibrium plus a correction from $\tau'$, which vanishes at $\bar E$.

## Sources

- R. Qesmi and A. Hammoumi, "Lifting Lockdown Control Measure Assessment: From Finite- to Infinite-Dimensional Epidemic Models for Covid-19", in *Analysis of Infectious Disease Problems (Covid-19) and Their Global Impact*, Infosys Science Foundation Series, Springer, Singapore (2021), 159–190, <https://doi.org/10.1007/978-981-16-2450-6_9>.
- The preprint of that chapter, arXiv:2012.05998 (2020), Section 1.7.2, "COVID-19 Model with Threshold-Type Delay" (system (1.27), Proposition 2, Theorems 3 and 4, and the instability part of Theorem 5 with its proof), <https://doi.org/10.48550/arXiv.2012.05998>.
