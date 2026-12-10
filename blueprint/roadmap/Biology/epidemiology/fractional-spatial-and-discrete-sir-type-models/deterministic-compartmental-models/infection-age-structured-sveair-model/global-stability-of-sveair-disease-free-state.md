# Global stability of SVEAIR disease-free state

This page concerns the long-time behaviour of the infection-age-structured SVEAIR model when its basic reproduction number $\mathcal{R}_0$ is at most one. It asks how solutions with nonnegative initial data behave relative to the disease-free steady state.

**Model.** In a closed population of constant size $N_0$ with birth and death rate $\mu$, let $S$ be susceptible, $V$ vaccinated, $R$ removed, and let $e(t,\theta)$, $a(t,\theta)$, $i(t,\theta)$ be densities of exposed, asymptomatic infectious and symptomatic infectious individuals by age $\theta$ since entering their class. With force of infection $\beta(t) = \int_0^\infty \bigl(\beta_A(\theta) a(t,\theta) + \beta_I(\theta) i(t,\theta)\bigr)d\theta$, where $\beta_A$ and $\beta_I$ are the age-dependent transmission rates of asymptomatic and symptomatic infectious individuals, vaccination rate $p$, vaccine efficacy $\epsilon \in [0,1]$ against infection, and loss rate $\zeta\epsilon$ of vaccinated individuals,

$$
\begin{aligned}
S' &= \mu N_0 - (p + \beta + \mu) S, \qquad V' = pS - \bigl(\zeta\epsilon + (1-\epsilon)\beta + \mu\bigr)V,\\
(\partial_t + \partial_\theta) e &= -(k + \mu) e, \qquad e(t,0) = \beta(t)\bigl(S + (1-\epsilon)V\bigr),\\
(\partial_t + \partial_\theta) a &= -\bigl(\gamma_A\xi + \chi(1-\xi) + \mu\bigr) a, \qquad a(t,0) = \textstyle\int_0^\infty k q\, e\, d\theta,\\
(\partial_t + \partial_\theta) i &= -(\gamma_I + \mu)\, i, \qquad i(t,0) = \textstyle\int_0^\infty \bigl(k(1-q)\, e + \chi(1-\xi)\, a\bigr) d\theta,
\end{aligned}
$$

where the age-dependent rates are: $k$ leaving latency, $q$ the fraction becoming asymptomatic, $\chi$ symptom onset among asymptomatics (a fraction $\xi$ recovers at rate $\gamma_A$ instead), and $\gamma_I$ recovery of symptomatics. Assume $\beta_A, \beta_I, k, \gamma_A, \gamma_I, \chi \in L^\infty(\mathbb R_+; \mathbb R_+)$ and $q, \xi \in L^\infty(\mathbb R_+; [0,1])$, and $\mu, N_0 > 0$, $\zeta \ge 0$, $p > 0$ (the Lyapunov functionals need $V^* > 0$); the source writes $p \in [0, 1]$, which is no restriction after rescaling time, since $p$ has the units of a rate.

**Reproduction number.** Writing $\Pi_g(s) = \exp(-\int_0^s g)$ for survival functions, set

$$
\mathcal{R}_A = \int_0^\infty kq\,\Pi_{k+\mu}\,ds \int_0^\infty \beta_A\,\Pi_{\gamma_A\xi + \chi(1-\xi) + \mu}\,ds,
$$

$$
\mathcal{R}_I = \Bigl(\int_0^\infty k(1-q)\Pi_{k+\mu}\,ds + \int_0^\infty kq\,\Pi_{k+\mu}\,ds \int_0^\infty \chi(1-\xi)\Pi_{\gamma_A\xi + \chi(1-\xi) + \mu}\,ds\Bigr)\int_0^\infty \beta_I\,\Pi_{\gamma_I + \mu}\,ds,
$$

$$
\mathcal{R}_0 = \frac{\mu N_0}{p + \mu}\Bigl(1 + \frac{p(1-\epsilon)}{\zeta\epsilon + \mu}\Bigr)(\mathcal{R}_A + \mathcal{R}_I).
$$

**Theorem.** If $\mathcal{R}_0 \le 1$, the disease-free steady state

$$
(S^*, V^*, e^*, a^*, i^*) = \Bigl(\frac{\mu N_0}{p+\mu},\ \frac{p\mu N_0}{(p+\mu)(\zeta\epsilon+\mu)},\ 0, 0, 0\Bigr)
$$

is globally asymptotically stable.

## Depends on

- [R0 and steady states of the SVEAIR age model](r0-and-steady-states-of-the-sveair-age-model.md)

## Proof depends on

- [Global well-posedness of the SVEAIR age model](global-well-posedness-of-the-sveair-age-model.md)

## Proof sketch

Global stability of the disease-free state uses Volterra-type Lyapunov functionals $g(x) = x - 1 - \ln x$ integrated against age-dependent weights, the standard technique for infection-age models.

## Sources

- Vasiliki Bitsouni, Nikolaos Gialelis and Vasilis Tsilidis, "An age-structured SVEAIR epidemiological model", *Mathematical Methods in the Applied Sciences* 47 (2024), 12460–12486, <https://doi.org/10.1002/mma.10165>. Preprint version: arXiv:2311.16049 (2023), Theorem 2, <https://doi.org/10.48550/arXiv.2311.16049>.
