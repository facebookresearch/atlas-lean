# Well-posedness of the filopodia population SDE

This page concerns a stochastic particle model of a crawling cell. The cell moves because of a population of adhering filopodia that are created, reproduce with mutation and die. It asks whether the Poisson-driven equation that defines this population is well posed, and how large the population can grow on a finite time interval.

**Model.** A crawling cell is driven by its adhering filopodia, each exerting a unit force in its own direction $\theta\in[0,2\pi)$, balanced by substrate friction $\gamma$. The population of filopodia is the finite point measure $\nu_t=\sum_{i=1}^{N_t}\delta_{\theta_i}$. Here $\delta_\theta$ is the Dirac mass at $\theta$, $\langle\nu,f\rangle=\int f\,d\nu$, and $N_t=\langle\nu_t,1\rangle$ is the number of filopodia. Write $\mathcal M$ for the set of finite point measures on $[0,2\pi]$, with the weak topology. Write $\mathbb D(\mathbb R_+,\mathcal M)$ for the space of càdlàg paths from $\mathbb R_+=[0,\infty)$ to $\mathcal M$. The velocity is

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

- $M_0(ds,d\theta,du)$ is a Poisson point measure on $\mathbb R_+\times[0,2\pi)\times\mathbb R_+$ with intensity $ds\,d\theta\,du$;
- $M_1(ds,di,du)$ and $M_3(ds,di,du)$ are Poisson point measures on $\mathbb R_+\times\mathbb N^*\times\mathbb R_+$ with intensity $ds\,n(di)\,du$, where $n$ is the counting measure on $\mathbb N^*=\{1,2,\dots\}$;
- $M_2(ds,di,d\theta,du)$ is a Poisson point measure on $\mathbb R_+\times\mathbb N^*\times[0,2\pi)\times\mathbb R_+$ with intensity $ds\,n(di)\,d\theta\,du$.

These measures are independent of each other and of $\nu_0$. Write $(\mathcal F_t)_{t\ge0}$ for the filtration they generate. The Poisson-driven equation is, for $t\ge0$,

$$\begin{aligned}\nu_t={}&\nu_0+\int_0^t\!\!\int\delta_\theta\,\mathbf 1_{u\le\frac{c}{2\pi}(1-N_{s^-}/\lambda)_+}\,M_0(ds,d\theta,du)\\&+\int_0^t\!\!\int\delta_{H^i(\nu_{s^-})}\mathbf 1_{i\le N_{s^-}}\mathbf 1_{u\le(1-\mu)r(s,H^i(\nu_{s^-});\nu_{s^-})(1-N_{s^-}/\lambda)_+}\,M_1(ds,di,du)\\&+\int_0^t\!\!\int\delta_\theta\,\mathbf 1_{i\le N_{s^-}}\mathbf 1_{u\le\mu r(s,H^i(\nu_{s^-});\nu_{s^-})(1-N_{s^-}/\lambda)_+g(\theta;H^i(\nu_{s^-}))}\,M_2(ds,di,d\theta,du)\\&-\int_0^t\!\!\int\delta_{H^i(\nu_{s^-})}\mathbf 1_{i\le N_{s^-}}\mathbf 1_{u\le d}\,M_3(ds,di,du).\end{aligned}$$

Here $\mathbf 1_A$ is the indicator of the condition $A$, and $N_{s^-}$ and $\nu_{s^-}$ are left limits at $s$. A solution is an $(\mathcal F_t)$-adapted process that satisfies this equation. $\mathbb E$ denotes expectation.

**Theorem.** Assume the reproduction rate is bounded, $0\le r\le\bar r$ for a constant $\bar r>0$, and $\mathbb E[N_0]<\infty$. The Poisson-driven equation has a càdlàg solution $\nu\in\mathbb D(\mathbb R_+,\mathcal M)$, and for every $T>0$

$$\mathbb E\Big[\sup_{t\le T}N_t\Big]\le\mathbb E[N_0]\,e^{\bar rT}+\frac{c}{\bar r}\big(e^{\bar rT}-1\big)<\infty .$$

Strong (pathwise) uniqueness holds.

## Expansion

Existence uses the bounded rates. The stopping times $\tau_N$ at which the population first exceeds $N$ tend to infinity. Taking expectations of $\sup_{s\le t\wedge\tau_N}N_s$ and dropping deaths gives a linear Gronwall inequality, hence the bound and the absence of explosion. The solution is built step by step along the successive jump times $T_k$, which is possible a.s. because the global jump rate is at most $c+(\bar r+d)N_t$. This construction also yields pathwise uniqueness.

This is the existence and uniqueness proposition of Section 3 of the source.

## Depends on

None.

## Proof depends on

- [Gronwall inequality in integral form](../../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- C. Etchegaray, N. Meunier, "Crawling migration under chemical signalling: a stochastic particle model", arXiv:1808.00210 (2018). <https://doi.org/10.48550/arXiv.1808.00210> — Proposition 3.2 (Section 3.1, "Existence and uniqueness").
