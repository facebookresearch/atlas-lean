# Monotonicity of pruned CMJ functionals

How do the mean, the distribution function and the quantiles of a functional of a vaccinated Crump–Mode–Jagers epidemic, such as its extinction time or its outbreak size, change when the vaccination function is increased at every time?

Approximate the early stage of an SIR-type epidemic in a large homogeneously mixing population by a Crump–Mode–Jagers (CMJ) branching process $Z = \{Z(t)\}_{t\ge0}$: each infective has an i.i.d. life history $(I,\xi)$, an infectious period $I$ and a point process $\xi$ of contact times, and every contact produces a new infective. Assume, as the source does throughout, that $Z$ is non-explosive. Model a vaccination programme by a function $\alpha : [0,\infty) \to [0,1]$, the immune fraction at time $t$; in the vaccinated process $Z_\alpha$ each birth occurring at time $t$ is deleted independently with probability $\alpha(t)$, together with all its descendants (**pruning**). Couple all $Z_\alpha$ on one probability space by deleting the $i$-th birth of $Z$, at time $b_i$, iff $U_i \le \alpha(b_i)$ for i.i.d. uniforms $U_i$ on $(0,1)$. Write $\alpha \prec \alpha'$ if $\alpha(t) \le \alpha'(t)$ for all $t$.

A nonnegative functional $f$ of the process, with values in $[0,\infty]$, is **monotone with pruning**, $f \in \mathcal P$, if $f(Z^P) \le f(Z)$ whenever $Z^P$ is a pruning of $Z$; examples are the extinction time $T = \inf\{t \ge 0 : Z(t) = 0\}$, the maximum number infected $M = \sup_t Z(t)$, the number $N(t)$ of infections in $(0,t]$, the total outbreak size $N(\infty)$, and indicators such as $\mathbf 1\{T > t\}$. Let $\mu^f_\alpha = \mathbb E[f(Z_\alpha)]$, $v^f_\alpha(x) = \mathbb P(f(Z_\alpha) \le x)$, and $x^f_{\alpha,p} = \inf\{x : v^f_\alpha(x) \ge p\}$, with $x^f_{\alpha,p} = \infty$ if $v^f_\alpha(x) < p$ for all $x$. Let $T_\alpha = \inf\{t \ge 0 : Z_\alpha(t) = 0\}$ be the extinction time of $Z_\alpha$ started from one infective, $v_\alpha(t) = \mathbb P(T_\alpha \le t)$ its distribution function, and $t_{\alpha,p} = \inf\{t : v_\alpha(t) \ge p\}$ its quantiles.

**Theorem.** If $f \in \mathcal P$ and $\alpha \prec \alpha'$, then $\mu^f_\alpha \ge \mu^f_{\alpha'}$, $v^f_\alpha(x) \le v^f_{\alpha'}(x)$ for all $x$, and $x^f_{\alpha',p} \le x^f_{\alpha,p}$ for all $p \in (0,1)$. In particular more vaccination gives a stochastically shorter epidemic: $v_\alpha(t) \le v_{\alpha'}(t)$ for all $t$ and $t_{\alpha',p} \le t_{\alpha,p}$.

## Expansion

Under the coupling, $\alpha \prec \alpha'$ means every birth deleted in $Z_\alpha$ is also deleted in $Z_{\alpha'}$, so $Z_{\alpha'}$ is a pruning of $Z_\alpha$ pathwise and $f(Z_{\alpha'}) \le f(Z_\alpha)$ almost surely; expectations, distribution functions and quantiles inherit the order.

## Sources

- Frank Ball, Miguel González, Rodrigo Martínez, Maroussia Slavtchova-Bojkova, "Stochastic monotonicity and continuity properties of functions defined on Crump-Mode-Jagers branching processes, with application to vaccination in epidemic modelling", arXiv (2014). Theorem 3.1, Theorem 3.3(a), Theorem 3.4(a), Corollary 3.1. <https://doi.org/10.48550/arXiv.1410.6020>. Published version: Bernoulli 20(4) (2014), 2076–2101, <https://doi.org/10.3150/13-bej551>; locators above refer to the arXiv version.
