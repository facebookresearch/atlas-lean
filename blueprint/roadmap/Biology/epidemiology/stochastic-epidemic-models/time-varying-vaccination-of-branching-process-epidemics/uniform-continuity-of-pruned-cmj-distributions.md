# Uniform continuity of pruned CMJ distributions

Fix a time horizon $t$ and a functional of a vaccinated Crump–Mode–Jagers epidemic that is monotone with pruning and sees the process only up to time $t$. How does the distribution function of this functional depend on the vaccination function on $[0,t]$, when no integrability of the functional is assumed?

Approximate the early stage of an SIR-type epidemic in a large homogeneously mixing population by a Crump–Mode–Jagers (CMJ) branching process $Z = \{Z(t)\}_{t\ge0}$: each infective has an i.i.d. life history $(I,\xi)$, an infectious period $I$ and a point process $\xi$ of contact times, and every contact produces a new infective. Assume, as the source does throughout, that $Z$ is non-explosive. Model a vaccination programme by a function $\alpha : [0,\infty) \to [0,1]$, the immune fraction at time $t$; in the vaccinated process $Z_\alpha$ each birth occurring at time $t$ is deleted independently with probability $\alpha(t)$, together with all its descendants (**pruning**). Couple all $Z_\alpha$ on one probability space by deleting the $i$-th birth of $Z$, at time $b_i$, iff $U_i \le \alpha(b_i)$ for i.i.d. uniforms $U_i$ on $(0,1)$. Write $\|\alpha - \alpha'\|_t = \sup_{s\le t}|\alpha(s) - \alpha'(s)|$.

A nonnegative functional $f$ of the process, with values in $[0,\infty]$, is **monotone with pruning**, $f \in \mathcal P$, if $f(Z^P) \le f(Z)$ whenever $Z^P$ is a pruning of $Z$; examples are the extinction time $T = \inf\{t \ge 0 : Z(t) = 0\}$, the maximum number infected $M = \sup_t Z(t)$, the number $N(t)$ of infections in $(0,t]$, the total outbreak size $N(\infty)$, and indicators such as $\mathbf 1\{T > t\}$. For $t > 0$, let $\mathcal P_t = \{f \in \mathcal P : f(Z) \text{ depends only on } \{Z(s) : s \le t\}\}$ be the class of all functionals that are monotone with pruning and depend only on the path of the process up to time $t$. Let $v^f_\alpha(x) = \mathbb P(f(Z_\alpha) \le x)$, for $x \ge 0$, be the distribution function of $f(Z_\alpha)$.

The **domination** is the hypothesis used for the continuity of the mean: there is a nonnegative functional $\hat f$ of the unvaccinated process $Z$ with $f(Z_\alpha) \le \hat f(Z)$ for all $\alpha$ and $\mathbb E[\hat f(Z)] < \infty$. It is not assumed here. The convergence below is uniform in the pair: for every $\varepsilon > 0$ there is $\delta > 0$ such that $\sup_x |v^f_\alpha(x) - v^f_{\alpha'}(x)| \le \varepsilon$ for all vaccination functions $\alpha, \alpha'$ with $\|\alpha - \alpha'\|_t \le \delta$.

**Theorem.** Fix $t > 0$ and $f \in \mathcal P_t$. Then, without the domination, $\sup_x |v^f_\alpha(x) - v^f_{\alpha'}(x)| \to 0$ as $\|\alpha - \alpha'\|_t \to 0$.

## Expansion

For continuity, $Z_\alpha$ and $Z_{\alpha'}$ differ on $[0,t]$ only if some birth $b_i \le t$ has $U_i$ between $\alpha(b_i)$ and $\alpha'(b_i)$; the expected number of such births is at most $\|\alpha - \alpha'\|_t\,\mathbb E[N(t)]$, which is finite and small.

## Sources

- Frank Ball, Miguel González, Rodrigo Martínez, Maroussia Slavtchova-Bojkova, "Stochastic monotonicity and continuity properties of functions defined on Crump-Mode-Jagers branching processes, with application to vaccination in epidemic modelling", arXiv (2014). Theorem 3.3(b). <https://doi.org/10.48550/arXiv.1410.6020>. Published version: Bernoulli 20(4) (2014), 2076–2101, <https://doi.org/10.3150/13-bej551>; locators above refer to the arXiv version.
