# Asymptotic behaviour of controlled SIR trajectories

Let $\beta$, $\gamma$ and $u_{\max}$ be real numbers with $\gamma>0$ and $u_{\max}<\beta$: the transmission rate, the recovery rate and the bound on the control. Let $u:\mathbb R\to\mathbb R$ be an [admissible control](is-admissible.md) with bound $u_{\max}$, that is, a Borel measurable function with $0\le u(t)\le u_{\max}$ for every $t$; in particular $u_{\max}\ge0$ and $\beta>0$. Let $(s,i)$, the susceptible and infectious densities, be a [trajectory of the controlled SIR system](is-solution.md)

$$
\dot s=-(\beta-u)\,s\,i,\qquad \dot i=(\beta-u)\,s\,i-\gamma\,i
$$

in the Carathéodory sense: $s$ and $i$ are continuous on $[0,\infty)$ and satisfy the integrated equations on $[0,t]$ for every $t\ge0$. Suppose that it starts in the [invariant triangle](triangle.md), that is, $s(0)>0$, $i(0)>0$ and $s(0)+i(0)\le1$. Then:

- $s$ is strictly decreasing on $[0,\infty)$;
- $i(t)\to0$ as $t\to\infty$;
- $s(t)$ tends, as $t\to\infty$, to a limit $s_\infty$ with $0<s_\infty<1$ and $s_\infty<\gamma/(\beta-u_{\max})$, the [immunity threshold under the constant control](threshold.md) $u_{\max}$.

## Sources

- Lorenzo Freddi, Dan Goreac, "Infinite horizon optimal control of a SIR epidemic under an ICU constraint", arXiv:2306.10513: Proposition 2.4 (asymptotics). <https://doi.org/10.48550/arXiv.2306.10513> Published version: Journal of Convex Analysis 31 (2024).
