# Partial-change theorem for Lotka–Volterra replicators

Let $n\ge1$ and let $f_i:\mathbb R^n\to\mathbb R$ be arbitrary fitness functions. Fix a time $t$ at which each density $P_i(t)$ is positive and has derivative given by the Lotka–Volterra equations

$$\dot P_i(t) = f_i\bigl(P_1(t), \dots, P_n(t)\bigr)\,P_i(t), \qquad i = 1, \dots, n.$$

Put $p_i = P_i/\sum_j P_j$, mean fitness $\bar f = \sum_j p_j f_j(P)$ and variance in fitness $\operatorname{Var}(f) = \sum_j p_j (f_j(P) - \bar f)^2$. Then at $t$ the frequencies obey the replicator equation

$$\dot p_i = \bigl(f_i(P) - \bar f\bigr)\,p_i,$$

and the part of the change in mean fitness due to changing frequencies equals the variance in fitness, which is nonnegative:

$$\sum_{i=1}^n \dot p_i\, f_i\bigl(P(t)\bigr) = \operatorname{Var}(f) \ge 0.$$

If every $s\mapsto f_i(P(s))$ is differentiable at $t$, with derivative $g_i$, then $\dot{\bar f}(t)=\operatorname{Var}(f)+\sum_i p_i g_i$. This equals $\operatorname{Var}(f)$ exactly when $\sum_i p_i g_i=0$.

## Expansion

The quotient rule and the Lotka–Volterra equations give $\dot p_i = f_i p_i - p_i\sum_j f_j p_j$, the replicator equation. Then $\sum_i f_i\dot p_i = \sum_i f_i(f_i - \bar f)p_i$, and subtracting $\bar f\sum_i (f_i - \bar f)p_i = 0$ gives $\sum_i (f_i - \bar f)^2 p_i$. This is the reading of Fisher's theorem advocated by Price and Ewens: only the frequency-change term equals the variance, and it carries no guarantee that mean fitness increases.

## Sources

- J. C. Baez, "The fundamental theorem of natural selection", Entropy 23 (2021) 1436, <https://doi.org/10.3390/e23111436>, PMCID PMC8624378 (not read; unverified). Section 1 (differentiable fitness for the total rate of change), Section 2, Equations (1)–(8) and Theorem 1.
