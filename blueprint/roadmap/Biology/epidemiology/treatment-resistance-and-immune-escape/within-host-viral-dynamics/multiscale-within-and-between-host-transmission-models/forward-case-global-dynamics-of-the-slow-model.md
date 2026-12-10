# Forward case global dynamics of the slow model

This page treats the global behaviour of the slow, between-host part of a multiscale COVID-19 model when its bifurcation at the threshold is forward. It asks whether the infection dies out or persists in the whole feasible region, depending on the between-host basic reproduction number.

In the [multiscale within- and between-host model](basic-reproduction-number-of-a-multiscale-model-with-environmental-transmission.md), set $\epsilon=0$ and replace the viral load by its quasi-steady state $V=f(Z)$. Here $\epsilon$ is the small constant that couples the fast within-host time scale to the slow between-host time scale. $f(Z)$ is the within-host viral load at the quasi-steady state of the fast within-host system when the concentration of virus in the environment is $Z$. The slow system is

$$\begin{aligned}
\dot S&=\Lambda-\beta_E(f(Z),E)SE-\beta_I(f(Z),I)SI-\beta_Z(Z)SZ-\mu S,\\
\dot E&=\beta_E(f(Z),E)SE+\beta_I(f(Z),I)SI+\beta_Z(Z)SZ-(\alpha+\mu)E,\\
\dot I&=\alpha E-(\omega+\gamma+\mu)I,\qquad \dot R=\gamma I-\mu R,\qquad \dot Z=\xi_EE+\xi_II-\delta Z .
\end{aligned}$$

Here $S,E,I,R$ are the numbers of susceptible, pre-symptomatic infected, symptomatic infected and recovered individuals, and $Z$ is the concentration of virus in the environment. $\Lambda$ is the generation rate of susceptible individuals and $\mu$ is the natural death rate. $\alpha$ is the transition rate from pre-symptomatic to symptomatic infection, $\omega$ is the disease-induced death rate and $\gamma$ is the recovery rate. $\xi_E$ and $\xi_I$ are the viral release rates to the environment from pre-symptomatic and symptomatic individuals, and $\delta$ is the viral removal rate from the environment. $\beta_E(V,E)$ and $\beta_I(V,I)$ are the human-to-human transmission rates from pre-symptomatic and symptomatic individuals, which increase with the viral load $V$, and $\beta_Z(Z)$ is the environment-to-human transmission rate. $\partial_V\beta_E(0,0)$ and $\partial_V\beta_I(0,0)$ are the partial derivatives of $\beta_E$ and $\beta_I$ with respect to the viral load $V$, taken at $V=0$ and $E=0$, respectively $I=0$. $\eta(Z)$ is the rate at which virus passes from the environment into the host in the within-host viral load equation, and $\eta'(0)$ is its derivative at $Z=0$.

Let $S_0=\Lambda/\mu$, $\theta_E=(\omega+\gamma+\mu)/\alpha$, $\theta_Z=(\alpha\xi_I+(\omega+\gamma+\mu)\xi_E)/(\delta\alpha)$,

$$\psi(I)=\frac{\mu m}{g(I)},\qquad m=\frac{(\alpha+\mu)(\omega+\gamma+\mu)}{\alpha\mu},$$

where $g(I)=\beta_E(f(\theta_ZI),\theta_EI)\theta_E+\beta_I(f(\theta_ZI),I)+\beta_Z(\theta_ZI)\theta_Z$. The between-host basic reproduction number is the sum of the contributions of pre-symptomatic, symptomatic and environmental transmission,

$$\mathcal R_0^b=\frac{S_0\beta_E(f(0),0)}{\alpha+\mu}+\frac{\alpha S_0\beta_I(f(0),0)}{(\alpha+\mu)(\omega+\gamma+\mu)}+\frac{S_0\beta_Z(0)(\alpha\xi_I+(\omega+\gamma+\mu)\xi_E)}{\delta(\alpha+\mu)(\omega+\gamma+\mu)}=\frac{S_0\,g(0)}{\mu m}.$$

The disease-free equilibrium is $(S,E,I,R,Z)=(S_0,0,0,0,0)$. The condition $\psi'(0)\ge-m$ is the forward case of [Backward bifurcation criterion in the slow model](backward-bifurcation-criterion-in-the-slow-model.md).

**Theorem.** Suppose $\psi'(0)\ge-m$, and let $\Omega_s=\{S,E,I,R\ge0,\ S+E+I+R\le S_0,\ 0\le Z\le(\xi_E+\xi_I)S_0/\delta\}$. If $\mathcal R_0^b<1$ and either $\eta'(0)=0$ or $\partial_V\beta_E(0,0)=\partial_V\beta_I(0,0)=0$, the disease-free equilibrium is globally asymptotically stable in $\Omega_s$; if $\mathcal R_0^b>1$, the disease is uniformly persistent in the interior of $\Omega_s$.

## Depends on

- [Basic reproduction number of a multiscale model with environmental transmission](basic-reproduction-number-of-a-multiscale-model-with-environmental-transmission.md)
- [Backward bifurcation criterion in the slow model](backward-bifurcation-criterion-in-the-slow-model.md)

## Proof depends on

- [Backward bifurcation criterion in the slow model](backward-bifurcation-criterion-in-the-slow-model.md)

## Expansion

The global result uses a linear Lyapunov function $L$ with $L'\le(\mathcal R_0^b-1)\,u\cdot Y$, where $Y$ collects the infected compartments and $u$ is a nonnegative weight vector, so that $L'=0$ forces $u\cdot Y=0$ when $\mathcal R_0^b<1$.

## Sources

- X. Wang, S. Wang, J. Wang, L. Rong, "A Multiscale Model of COVID-19 Dynamics", Bulletin of Mathematical Biology (2022), Theorem 1 (Sect. 3.1.3, Stability Analysis for Forward Bifurcation), <https://doi.org/10.1007/s11538-022-01058-8>, PMCID PMC9360740.
