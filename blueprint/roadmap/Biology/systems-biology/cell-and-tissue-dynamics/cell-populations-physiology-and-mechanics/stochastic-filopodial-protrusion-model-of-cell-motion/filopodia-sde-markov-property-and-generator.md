# Filopodia SDE Markov property and generator

This page concerns a stochastic model of a crawling cell whose adherent filopodia form a measure-valued birth–death–mutation process, defined as the solution of a stochastic differential equation driven by Poisson point measures. It asks whether this solution is a Markov process, and which operator generates its dynamics.

**Setting.** A filopodium is described by its orientation $\theta\in[0,2\pi)$, a point of the circle. The filopodia at time $t$ have orientations $\theta_1,\dots,\theta_{N_t}$, encoded by the point measure $\nu_t=\sum_{i=1}^{N_t}\delta_{\theta_i}$. Here $\delta_\theta$ (and likewise $\delta_z$) is the Dirac measure (unit point mass) at the orientation $\theta$ (or $z$). So $\nu+\delta_\theta$ is the population $\nu$ with one filopodium of orientation $\theta$ added, and $\nu-\delta_\theta$ is $\nu$ with one filopodium of orientation $\theta$ removed. For a measure $\nu$ and a function $f$, $\langle\nu,f\rangle=\int f\,d\nu$. So $N_t=\langle\nu_t,1\rangle$ is the number of filopodia at time $t$, and $N_0$ is the number at time $0$, which may be random. $\mathcal M$ is the set of finite point measures on the circle. $\mathbb E$ denotes expectation.

The filopodial population evolves as a structured population with four events. Isotropic creation happens at total rate $c$, with a uniform orientation. Each filopodium dies at rate $d$. A filopodium of orientation $\theta$ reproduces at rate $r(\theta,\nu)$, with $0\le r(\theta,\nu)\le\bar r$ for a constant $\bar r$. The offspring is an exact copy with probability $1-\mu$, or, with probability $\mu$, a new filopodium with orientation $z$ drawn from a probability density $g(z;\theta)$ centred at $\theta$. The process is the solution of a stochastic differential equation driven by independent Poisson point measures, one per event type, thinned by indicator functions to the state-dependent rates. To pick an individual, the equation sorts the orientations of $\nu$ by an arbitrary fixed order and labels them $1,\dots,N$. This is the auxiliary ordering used to label individuals.

In the generator below, $\Phi$ is a bounded measurable real function on $\mathcal M$. $d\theta$ and $dz$ denote the uniform (Lebesgue) measure on $[0,2\pi)$. An integral against $\nu(d\theta)$ sums over the filopodia of $\nu$, that is $\int h(\theta)\,\nu(d\theta)=\sum_i h(\theta_i)$. The infinitesimal generator $L$ gives $L\Phi(\nu)$ as the derivative at $t=0$ of $\mathbb E[\Phi(\nu_t)]$ when the process starts at $\nu_0=\nu$. The law of the process is the probability distribution of its path $(\nu_t)_{t\ge0}$.

**Proposition (Markov property).** Let $(\nu_t)_{t\ge0}$ be the solution of the stochastic differential equation, as in [Filopodia SDE existence, uniqueness, size bound](filopodia-sde-existence-uniqueness-size-bound.md), with $\mathbb E[N_0]<\infty$. The solution is a Markov process with infinitesimal generator, for bounded measurable $\Phi$,

$$
\begin{aligned}
L\Phi(\nu)={}&\int\frac c{2\pi}\big[\Phi(\nu+\delta_\theta)-\Phi(\nu)\big]d\theta+\int(1-\mu)\,r(\theta,\nu)\big[\Phi(\nu+\delta_\theta)-\Phi(\nu)\big]\nu(d\theta)\\
&+\int\mu\,r(\theta,\nu)\int\big[\Phi(\nu+\delta_z)-\Phi(\nu)\big]g(z;\theta)\,dz\,\nu(d\theta)+\int d\,\big[\Phi(\nu-\delta_\theta)-\Phi(\nu)\big]\nu(d\theta).
\end{aligned}
$$

In particular its law does not depend on the auxiliary ordering used to label individuals.

## Depends on

- [Filopodia SDE existence, uniqueness, size bound](filopodia-sde-existence-uniqueness-size-bound.md)

## Proof depends on

None.

## Sources

- C. Etchegaray, N. Meunier, "A stochastic model for protrusion activity" (2018), Section 3.2, Proposition 3.4. <https://doi.org/10.48550/arXiv.1808.00217>
