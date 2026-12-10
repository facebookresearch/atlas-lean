# Backward bifurcation criterion in the slow model

This page asks when the slow, between-host part of a multiscale COVID-19 model with viral-load-dependent and environmental transmission has a forward or a backward bifurcation at its threshold, as the inflow of susceptible individuals varies, and how many endemic equilibria it can then have.

In the [multiscale within- and between-host model](basic-reproduction-number-of-a-multiscale-model-with-environmental-transmission.md), set $\epsilon=0$ and replace the viral load by its quasi-steady state $V=f(Z)$. Here $\epsilon$ is the small constant that couples the fast within-host time scale to the slow between-host time scale. $f(Z)$ is the within-host viral load at the quasi-steady state of the fast within-host system when the concentration of virus in the environment is $Z$, and $f$ is strictly increasing in $Z$. The slow system is

$$\begin{aligned}
\dot S&=\Lambda-\beta_E(f(Z),E)SE-\beta_I(f(Z),I)SI-\beta_Z(Z)SZ-\mu S,\\
\dot E&=\beta_E(f(Z),E)SE+\beta_I(f(Z),I)SI+\beta_Z(Z)SZ-(\alpha+\mu)E,\\
\dot I&=\alpha E-(\omega+\gamma+\mu)I,\qquad \dot R=\gamma I-\mu R,\qquad \dot Z=\xi_EE+\xi_II-\delta Z .
\end{aligned}$$

Here $S,E,I,R$ are the numbers of susceptible, pre-symptomatic infected, symptomatic infected and recovered individuals, and $Z$ is the concentration of virus in the environment. $\Lambda$ is the generation rate of susceptible individuals and $\mu$ is the natural death rate. $\alpha$ is the transition rate from pre-symptomatic to symptomatic infection, $\omega$ is the disease-induced death rate and $\gamma$ is the recovery rate. $\xi_E$ and $\xi_I$ are the viral release rates to the environment from pre-symptomatic and symptomatic individuals, and $\delta$ is the viral removal rate from the environment. $\beta_E(V,E)$ and $\beta_I(V,I)$ are the human-to-human transmission rates from pre-symptomatic and symptomatic individuals, and $\beta_Z(Z)$ is the environment-to-human transmission rate. They are positive, non-increasing in $E$, $I$ and $Z$ respectively, and $\beta_E$, $\beta_I$ increase with the viral load $V$ and are concave downward.

At an equilibrium, $E=\theta_EI$, $R=\theta_RI$, $Z=\theta_ZI$ with $\theta_E=(\omega+\gamma+\mu)/\alpha$, $\theta_R=\gamma/\mu$, $\theta_Z=(\alpha\xi_I+(\omega+\gamma+\mu)\xi_E)/(\delta\alpha)$, and $S$ must lie on both curves

$$\phi(I)=S_0-mI,\qquad \psi(I)=\frac{\mu m}{g(I)},\qquad m=\frac{(\alpha+\mu)(\omega+\gamma+\mu)}{\alpha\mu},$$

where $S_0=\Lambda/\mu$ and $g(I)=\beta_E(f(\theta_ZI),\theta_EI)\theta_E+\beta_I(f(\theta_ZI),I)+\beta_Z(\theta_ZI)\theta_Z$. The between-host basic reproduction number is the sum of the contributions of pre-symptomatic, symptomatic and environmental transmission,

$$\mathcal R_0^b=\frac{S_0\beta_E(f(0),0)}{\alpha+\mu}+\frac{\alpha S_0\beta_I(f(0),0)}{(\alpha+\mu)(\omega+\gamma+\mu)}+\frac{S_0\beta_Z(0)(\alpha\xi_I+(\omega+\gamma+\mu)\xi_E)}{\delta(\alpha+\mu)(\omega+\gamma+\mu)}=\frac{S_0\,g(0)}{\mu m}.$$

Under the standing assumptions $g$ is strictly concave, so $\psi$ is strictly convex, and $\phi(0)>\psi(0)$ iff $\mathcal R_0^b>1$. The disease-free equilibrium is $(S,E,I,R,Z)=(S_0,0,0,0,0)$, and an endemic equilibrium is an equilibrium with $I>0$.

**Lemma.** With $S_0=\Lambda/\mu$ as the bifurcation parameter, the slow system has a transcritical bifurcation at $\mathcal R_0^b=1$. It is backward if $\psi'(0)<-m$ and forward if $\psi'(0)\ge-m$. In the backward case there is $\mathcal R_0^{b,c}\in(0,1)$ such that for $\mathcal R_0^b\in(\mathcal R_0^{b,c},1)$ two endemic equilibria coexist with the disease-free one.

## Depends on

- [Basic reproduction number of a multiscale model with environmental transmission](basic-reproduction-number-of-a-multiscale-model-with-environmental-transmission.md)

## Proof depends on

None.

## Expansion

Positive equilibria are intersections of the decreasing line $\phi$ with the convex curve $\psi$. Writing $S_0=h(I)=mI+\psi(I)$ along equilibria, $h$ is strictly convex; if $h'(0)=m+\psi'(0)\ge0$ then $I=h^{-1}(S_0)$ is a single increasing branch emanating from $S_0=\psi(0)$ (forward), whereas if $h'(0)<0$ then $h$ has a minimum at some $I_c>0$, giving two branches over $S_0\in(h(I_c),\psi(0))$ that meet at a fold (backward). Viral-load dependence enters through $f'$: transmission rises with prevalence because more environmental virus raises within-host load, which can outweigh the prevalence-driven reduction in contact.

## Sources

- X. Wang, S. Wang, J. Wang, L. Rong, "A Multiscale Model of COVID-19 Dynamics", Bulletin of Mathematical Biology (2022), Lemma 1 (Sect. 3.1.2, Existence of Forward and Backward Bifurcations, Cases I and II), <https://doi.org/10.1007/s11538-022-01058-8>, PMCID PMC9360740.
