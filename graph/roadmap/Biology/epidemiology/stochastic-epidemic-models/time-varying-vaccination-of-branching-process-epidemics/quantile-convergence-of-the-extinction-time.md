# Quantile convergence of the extinction time

When a sequence of vaccination functions converges uniformly to a limit, do the quantiles of the extinction time of the vaccinated Crump–Mode–Jagers epidemic converge to the quantiles for the limit, and which convergence of the vaccination functions is needed?

Approximate the early stage of an SIR-type epidemic in a large homogeneously mixing population by a Crump–Mode–Jagers (CMJ) branching process $Z = \{Z(t)\}_{t\ge0}$: each infective has an i.i.d. life history $(I,\xi)$, an infectious period $I$ and a point process $\xi$ of contact times, and every contact produces a new infective. Assume, as the source does throughout, that $Z$ is non-explosive. Model a vaccination programme by a function $\alpha : [0,\infty) \to [0,1]$, the immune fraction at time $t$; in the vaccinated process $Z_\alpha$ each birth occurring at time $t$ is deleted independently with probability $\alpha(t)$, together with all its descendants (**pruning**). Write $\|\alpha - \alpha'\|_t = \sup_{s\le t}|\alpha(s) - \alpha'(s)|$. A sequence $\alpha_n$ of vaccination functions converges to $\alpha$ uniformly on $[0,\infty)$ if $\sup_{s\ge0}|\alpha_n(s)-\alpha(s)| \to 0$.

Let $T_\alpha = \inf\{t \ge 0 : Z_\alpha(t) = 0\}$ be the extinction time of $Z_\alpha$ started from one infective, $v_\alpha(t) = \mathbb P(T_\alpha \le t)$ its distribution function and, for $p \in (0,1)$, $t_{\alpha,p} = \inf\{t : v_\alpha(t) \ge p\}$ its quantile of order $p$, with $t_{\alpha,p} = \infty$ if $v_\alpha(t) < p$ for all $t$. For a set $A$, $\mathbf 1_A$ is its indicator function.

**Theorem.** Let $p \in (0,1)$. Then, for the extinction time, if $\alpha_n \to \alpha$ uniformly on $[0,\infty)$, $t_{\alpha,p} < \infty$ and $v_\alpha$ is continuous and strictly increasing at $t_{\alpha,p}$, then $t_{\alpha_n,p} \to t_{\alpha,p}$.

Convergence in $\|\cdot\|_t$ for a fixed $t$ does not suffice here: take $\alpha \equiv 0$ and $\alpha_n = \mathbf 1_{(t,\infty)}$.

## Sources

- Frank Ball, Miguel González, Rodrigo Martínez, Maroussia Slavtchova-Bojkova, "Stochastic monotonicity and continuity properties of functions defined on Crump-Mode-Jagers branching processes, with application to vaccination in epidemic modelling", arXiv (2014). Section 2 (model and coupling construction), Corollary 3.3(b). <https://doi.org/10.48550/arXiv.1410.6020>. Published version: Bernoulli 20(4) (2014), 2076–2101, <https://doi.org/10.3150/13-bej551>; locators above refer to the arXiv version.
