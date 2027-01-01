# Continuity of the extinction-time distribution

Consider the extinction time of a vaccinated Crump–Mode–Jagers epidemic started from one infective. Under which condition on the infectious period has the distribution function of this extinction time no jumps, whatever the vaccination function?

Approximate the early stage of an SIR-type epidemic in a large homogeneously mixing population by a Crump–Mode–Jagers (CMJ) branching process $Z = \{Z(t)\}_{t\ge0}$: each infective has an i.i.d. life history $(I,\xi)$, an infectious period $I$ and a point process $\xi$ of contact times, and every contact produces a new infective. Assume, as the source does throughout, that $Z$ is non-explosive. Model a vaccination programme by a function $\alpha : [0,\infty) \to [0,1]$, the immune fraction at time $t$; in the vaccinated process $Z_\alpha$ each birth occurring at time $t$ is deleted independently with probability $\alpha(t)$, together with all its descendants (**pruning**).

Let $T_\alpha = \inf\{t \ge 0 : Z_\alpha(t) = 0\}$ be the extinction time of $Z_\alpha$ started from one infective, and $v_\alpha(t) = \mathbb P(T_\alpha \le t)$ its distribution function. The infectious period $I$ is **continuous** if it is a continuous random variable, that is, $\mathbb P(I = s) = 0$ for every $s$.

**Theorem.** If the infectious period $I$ is continuous, $v_\alpha$ is a continuous distribution function for every $\alpha$.

## Sources

- Frank Ball, Miguel González, Rodrigo Martínez, Maroussia Slavtchova-Bojkova, "Stochastic monotonicity and continuity properties of functions defined on Crump-Mode-Jagers branching processes, with application to vaccination in epidemic modelling", arXiv (2014). Section 2 (model and coupling construction), Theorem 3.5. <https://doi.org/10.48550/arXiv.1410.6020>. Published version: Bernoulli 20(4) (2014), 2076–2101, <https://doi.org/10.3150/13-bej551>; locators above refer to the arXiv version.
