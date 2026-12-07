# Filopodia SDE existence, uniqueness, size bound

This page concerns a stochastic model of a crawling cell whose adherent filopodia form a measure-valued birth–death–mutation process. It asks whether the stochastic differential equation that defines this process has a solution, whether that solution is unique, and how large the filopodial population can become on a finite time interval.

**Setting.** A filopodium is described by its orientation $\theta\in[0,2\pi)$, a point of the circle. The filopodia at time $t$ have orientations $\theta_1,\dots,\theta_{N_t}$, encoded by the point measure $\nu_t=\sum_{i=1}^{N_t}\delta_{\theta_i}$. Here $\delta_\theta$ is the Dirac measure (unit point mass) at $\theta$, so each filopodium contributes one atom. For a measure $\nu$ and a function $f$ on the circle, $\langle\nu,f\rangle=\int f\,d\nu$. So $N_t=\langle\nu_t,1\rangle$ is the number of filopodia at time $t$, and $N_0$ is the number of filopodia at time $0$, which may be random. $\mathcal M$ is the set of finite point measures on the circle. $\mathbb D(\mathbb R_+,\mathcal M)$ is the space of càdlàg paths $t\mapsto\nu_t$ (right-continuous with left limits) with values in $\mathcal M$. $\mathbb E$ denotes expectation, and $e$ is the base of the natural exponential.

The filopodial population evolves as a structured population with four events. Isotropic creation happens at total rate $c$, with a uniform orientation. Each filopodium dies at rate $d$. A filopodium of orientation $\theta$ reproduces at rate $r(\theta,\nu)$. The offspring is an exact copy with probability $1-\mu$, or, with probability $\mu$, a new filopodium with orientation drawn from a kernel $g(z;\theta)$ centred at $\theta$. The reproduction rate may depend on the whole population, for example through the cell velocity $\vec V_t$ given by $\gamma\,\vec V_t=(\langle\nu_t,\cos\rangle,\langle\nu_t,\sin\rangle)$, where $\gamma$ is the substrate friction coefficient. Write the process as the solution of a stochastic differential equation driven by independent Poisson point measures. There is one measure per event type, thinned by indicator functions to the state-dependent rates. For $T>0$, $\sup_{t\le T}N_t$ is the largest number of filopodia present at any time $t$ in $[0,T]$.

**Proposition (existence, uniqueness, moment bound).** Assume the reproduction rate is bounded, $0\le r(\theta,\nu)\le\bar r$ for a constant $\bar r>0$ and all orientations $\theta$ and populations $\nu$, and $\mathbb E[N_0]<\infty$. Then there is a solution $\nu\in\mathbb D(\mathbb R_+,\mathcal M)$ (càdlàg paths in finite point measures on the circle), pathwise uniqueness holds, and for every $T>0$

$$
\mathbb E\Big[\sup_{t\le T}N_t\Big]\le\mathbb E[N_0]\,e^{\bar rT}+\frac c{\bar r}\big(e^{\bar rT}-1\big)<\infty .
$$

## Expansion

The total jump rate is at most $c+(\bar r+d)N_t$, so jump times can be defined recursively. Dropping deaths and taking expectations up to the stopping times $\tau_n=\inf\{t:N_t\ge n\}$ gives $\mathbb E[\sup_{s\le t\wedge\tau_n}N_s]\le\mathbb E[N_0]+cT+\bar r\int_0^t\mathbb E[\sup_{u\le s\wedge\tau_n}N_u]\,ds$. Gronwall yields the bound, which forces $\tau_n\to\infty$ and excludes explosion, and Fatou removes the localization. Uniqueness holds because jump times and marks are determined pathwise by the driving measures.

## Depends on

None.

## Proof depends on

- [Gronwall inequality in integral form](../../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- C. Etchegaray, N. Meunier, "A stochastic model for protrusion activity" (2018), Section 3.1, Proposition 3.3. <https://doi.org/10.48550/arXiv.1808.00217>
