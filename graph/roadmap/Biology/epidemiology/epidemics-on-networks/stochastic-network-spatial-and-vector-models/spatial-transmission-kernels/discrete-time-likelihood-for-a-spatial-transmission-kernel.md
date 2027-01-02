# Discrete-time likelihood for a spatial transmission kernel

Let units $i = 1, \dots, n$ have pairwise distances $r_{ij}$, and let a parametric [transmission kernel](unit-level-reproduction-number-from-a-transmission-kernel.md) $h_\theta(r) \ge 0$ give the daily infection hazard exerted by an infectious unit on a susceptible unit at distance $r$. Observe, on the days $1, 2, \dots$, which units are infectious, and for each unit its [fate](fate.md): infected on day $t_{\mathrm{inf},m}$ (set $M$), culled uninfected on day $t_{\mathrm{cul},l}$ (set $\mathcal C$), or neither infected nor culled by the end of observation $t_{\mathrm{end}}$ (set $K$). The [force of infection](force-of-infection.md) on unit $i$ on day $t$ and its [sum](cumulative-force.md) through day $t$ are

$$\lambda_i(t) \;=\; \sum_{j \ne i} h_\theta(r_{ij})\, \mathbf 1\{j \text{ infectious on day } t\}, \qquad \Lambda_i(t) \;=\; \sum_{s = 1}^{t} \lambda_i(s).$$

**Definition.** The *log-likelihood* of $\theta$ is

$$\ell(\theta) \;=\; -\sum_{k \in K} \Lambda_k(t_{\mathrm{end}} - 1) \;-\; \sum_{l \in \mathcal C} \Lambda_l(t_{\mathrm{cul},l} - 1) \;+\; \sum_{m \in M} \Bigl[\log\bigl(1 - e^{-\lambda_m(t_{\mathrm{inf},m})}\bigr) - \Lambda_m(t_{\mathrm{inf},m} - 1)\Bigr],$$

an extended real number, with $\log 0 = -\infty$. The days that count start at day $1$. For a censored unit, in $K$ or in $\mathcal C$, the day just before censoring is counted and the censoring day itself is not, so the unit contributes the logarithm of its probability to escape on the days $1, \dots, t_{\mathrm{end}} - 1$ or $1, \dots, t_{\mathrm{cul},l} - 1$. If a unit is infected on a day without any force of infection on it, then $\ell(\theta) = -\infty$.

**Model.** The observation schedule is fixed: which units are infectious on each day, the days of culling and the end of observation are given, not random. Only the infection trials are random. For every unit $i$ and every day $t$, let $A_{i,t}$ be the event that $i$ is infected on day $t$ if it is still susceptible then. Assume that all these events are jointly independent, across the units and across the days, and that $A_{i,t}$ has the probability $q_i(t) = 1 - e^{-\lambda_i(t)}$. Independence among the units on each single day would not be enough. Then the probability that $i$ remains uninfected through day $t$ [is](measure-real-uninfected-through.md) $e^{-\Lambda_i(t)}$, and $\ell(\theta)$ [is](log-measure-fates-eq-log-likelihood.md) the logarithm of the probability that the [events of the given fates](fate-event.md) of all units occur together. This is the probability of an intersection of trial events, and not a model of why or when units are censored.

As a definition, the formula takes any real numbers $r_{ij}$ and any real functions $h_\theta$, with $\log x = -\infty$ for $x \le 0$. It takes any natural numbers as days, and $\Lambda_i(t - 1)$ is $0$ for $t = 0$.

## Remarks

The source's claims beyond the statement above. Maximizing $\ell$ gives the kernel estimate, with confidence regions from the profile likelihood. With the logistic kernel $h(r) = h_0/(1 + (r/r_0)^\alpha)$ fitted to the 2003 Dutch avian influenza epidemic, the estimated hazard was about $2 \times 10^{-3}$ per day between neighbouring farms and fell steeply with distance, and alternative kernel shapes were compared by Akaike's information criterion.

## Sources

- G. J. Boender, T. J. Hagenaars, A. Bouma, G. Nodelijk, A. R. W. Elbers, M. C. M. de Jong, M. van Boven, "Risk maps for the spread of highly pathogenic avian influenza in poultry", *PLoS Computational Biology* 3(4) (2007) e71, Methods, "Parameter Estimation" (Equations 7–11), <https://doi.org/10.1371/journal.pcbi.0030071> (PMC1853123).
