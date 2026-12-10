# Markov property of the filopodia process

This page concerns the filopodia population of a crawling cell in a stochastic particle model. The population is defined pathwise by a Poisson-driven equation that labels filopodia through an arbitrary ordering. It asks which evolution law this pathwise solution follows, and whether that law depends on the chosen labelling.

**Model.** A crawling cell is driven by its adhering filopodia, each exerting a unit force in its own direction $\theta\in[0,2\pi)$, balanced by substrate friction $\gamma$. The population of filopodia is the finite point measure $\nu_t=\sum_{i=1}^{N_t}\delta_{\theta_i}$. Here $\delta_\theta$ is the Dirac mass at $\theta$, $\langle\nu,f\rangle=\int f\,d\nu$, and $N_t=\langle\nu_t,1\rangle$ is the number of filopodia. Write $\mathcal M$ for the set of finite point measures on $[0,2\pi]$, with the weak topology. The velocity is

$$\gamma\vec V_t=\big(\langle\nu_t,\cos\rangle,\ \langle\nu_t,\sin\rangle\big),\qquad \vec V_t=v_t(\cos\theta_t,\sin\theta_t),$$

so $v_t$ is the speed and $\theta_t$ is the direction of motion.

Filopodia evolve like an adaptive structured population with logistic resource limitation at capacity $\lambda$:

- *creation*: new filopodia appear isotropically, with intensity $\frac{c}{2\pi}(1-N_t/\lambda)_+\,d\theta$ in direction $\theta\in[0,2\pi)$, so at total rate $c(1-N_t/\lambda)_+$. The source's (4)–(5) print the intensity $c(1-N_t/\lambda)_+\,d\theta$, whose total rate $2\pi c(1-N_t/\lambda)_+$ is incompatible with its moment and jump-rate bounds in $c$ (for $N_0=0$, $r\equiv0$, $d=0$ and $\lambda\to\infty$ one gets $\mathbb E N_T\to2\pi cT>cT$); the page normalizes the intensity so that those bounds hold;
- *reproduction*: each filopodium of direction $\theta_i$ reproduces at rate $r(t,\theta_i;\nu_t)(1-N_t/\lambda)_+$, the offspring keeping the direction with probability $1-\mu$ and otherwise taking a direction drawn from a kernel $g(\cdot;\theta_i)$ around $\theta_i$;
- *death*: each filopodium disappears at rate $d$.

Polarization enters through the reproduction rate. Write $f(\theta;m,\kappa)=\dfrac{e^{\kappa\cos(\theta-m)}}{2\pi I_0(\kappa)}$ for the von Mises density with mean direction $m$ and concentration $\kappa$. Here $I_0$ is the modified Bessel function of the first kind of order $0$. Under a chemical gradient in direction $\theta_g$,

$$r(t,\theta_i;\nu_t)=r^*\Big(\big[1-\tfrac{\kappa_2(t)}{2\beta}\big]f(\theta_i;\theta_t,\kappa(v_t))+\tfrac{\kappa_2(t)}{2\beta}f(\theta_i;\theta_g,\kappa_2)\Big),\qquad \kappa(v)=\beta\tanh(\alpha v),$$

with constants $r^*>0$, $\alpha\ge0$ and $\beta>0$. This mixes self-reinforcement of the current direction of motion with a bias towards the signal. The signal has sensitivity $\kappa_2(t)\le2\beta$, a positive function of time.

**Construction.** The process is constructed pathwise as the solution of a stochastic differential equation driven by independent Poisson point measures, with thinning by indicator functions and with individuals labelled through an ordering of their traits. Fix an arbitrary order $\preceq$ on $[0,2\pi)$. For $\nu=\sum_{i=1}^n\delta_{\theta_i}$, let $H^i(\nu)$ be the $i$-th of $\theta_1,\dots,\theta_n$ in the order $\preceq$. Let $\nu_0\in\mathcal M$ be the initial population, possibly random. The driving measures are as follows:

- $M_0(ds,d\theta,du)$ is a Poisson point measure on $\mathbb R_+\times[0,2\pi)\times\mathbb R_+$ with intensity $ds\,d\theta\,du$, where $\mathbb R_+=[0,\infty)$;
- $M_1(ds,di,du)$ and $M_3(ds,di,du)$ are Poisson point measures on $\mathbb R_+\times\mathbb N^*\times\mathbb R_+$ with intensity $ds\,n(di)\,du$, where $n$ is the counting measure on $\mathbb N^*=\{1,2,\dots\}$;
- $M_2(ds,di,d\theta,du)$ is a Poisson point measure on $\mathbb R_+\times\mathbb N^*\times[0,2\pi)\times\mathbb R_+$ with intensity $ds\,n(di)\,d\theta\,du$.

These measures are independent of each other and of $\nu_0$. The Poisson-driven equation is, for $t\ge0$,

$$\begin{aligned}\nu_t={}&\nu_0+\int_0^t\!\!\int\delta_\theta\,\mathbf 1_{u\le\frac{c}{2\pi}(1-N_{s^-}/\lambda)_+}\,M_0(ds,d\theta,du)\\&+\int_0^t\!\!\int\delta_{H^i(\nu_{s^-})}\mathbf 1_{i\le N_{s^-}}\mathbf 1_{u\le(1-\mu)r(s,H^i(\nu_{s^-});\nu_{s^-})(1-N_{s^-}/\lambda)_+}\,M_1(ds,di,du)\\&+\int_0^t\!\!\int\delta_\theta\,\mathbf 1_{i\le N_{s^-}}\mathbf 1_{u\le\mu r(s,H^i(\nu_{s^-});\nu_{s^-})(1-N_{s^-}/\lambda)_+g(\theta;H^i(\nu_{s^-}))}\,M_2(ds,di,d\theta,du)\\&-\int_0^t\!\!\int\delta_{H^i(\nu_{s^-})}\mathbf 1_{i\le N_{s^-}}\mathbf 1_{u\le d}\,M_3(ds,di,du).\end{aligned}$$

Here $\mathbf 1_A$ is the indicator of the condition $A$, and $N_{s^-}$ and $\nu_{s^-}$ are left limits at $s$. $\mathbb E$ denotes expectation. Under the assumptions below, [Well-posedness of the filopodia population SDE](well-posedness-of-the-filopodia-population-sde.md) gives a càdlàg solution of this equation, and that solution is pathwise unique.

**Theorem.** Assume the reproduction rate is bounded, $0\le r\le\bar r$ for a constant $\bar r>0$, and $\mathbb E[N_0]<\infty$, and let $\nu$ be the solution of the Poisson-driven equation. The solution is a Markov process with generator

$$L\Phi(\nu)=\frac{c}{2\pi}\Big(1-\tfrac{N}{\lambda}\Big)_+\int_0^{2\pi}\big[\Phi(\nu+\delta_\theta)-\Phi(\nu)\big]d\theta+\sum_{i=1}^{N}\Big(1-\tfrac{N}{\lambda}\Big)_+r(t,\theta_i;\nu)\Big[(1-\mu)\big(\Phi(\nu+\delta_{\theta_i})-\Phi(\nu)\big)+\mu\int\big(\Phi(\nu+\delta_z)-\Phi(\nu)\big)g(z;\theta_i)\,dz\Big]+d\sum_{i=1}^N\big[\Phi(\nu-\delta_{\theta_i})-\Phi(\nu)\big],$$

acting on bounded measurable $\Phi:\mathcal M\to\mathbb R$, with $N=\langle\nu,1\rangle$ and $\nu=\sum_{i=1}^N\delta_{\theta_i}$. In particular the law of $(\nu_t)$ does not depend on the arbitrary ordering used to label filopodia.

## Expansion

For the generator, write $\Phi(\nu_t)$ as $\Phi(\nu_0)$ plus a sum of jumps, express each family of jumps as an integral against the corresponding Poisson measure, and take expectations of the compensated integrals.

This is the Markov property proposition of Section 3 of the source.

## Depends on

- [Well-posedness of the filopodia population SDE](well-posedness-of-the-filopodia-population-sde.md)

## Proof depends on

- [Well-posedness of the filopodia population SDE](well-posedness-of-the-filopodia-population-sde.md)

## Sources

- C. Etchegaray, N. Meunier, "Crawling migration under chemical signalling: a stochastic particle model", arXiv:1808.00210 (2018). <https://doi.org/10.48550/arXiv.1808.00210> — Proposition 3.3 (Section 3.2, "Markov property").
