# Invariance of the triangle under controlled SIR dynamics

Let $\beta$, $\gamma$ and $u_{\max}$ be real numbers with $\gamma\ge0$: the transmission rate, the recovery rate and the bound on the control. Let $u:\mathbb R\to\mathbb R$ be an [admissible control](is-admissible.md) with bound $u_{\max}$, that is, a Borel measurable function with $0\le u(t)\le u_{\max}$ for every $t$. Let $(s,i)$, the susceptible and infectious densities, be a [trajectory of the controlled SIR system](is-solution.md) in the Carathéodory sense: $s$ and $i$ are continuous on $[0,\infty)$ and, for every $t\ge0$,

$$
s(t)=s(0)-\int_0^t(\beta-u)\,s\,i\,d\tau,\qquad i(t)=i(0)+\int_0^t\bigl((\beta-u)\,s\,i-\gamma\,i\bigr)\,d\tau.
$$

If the initial state $(s(0),i(0))$ lies in the [invariant triangle](triangle.md)

$$
\mathbb T=\{(x,y):\ 0<x\le1,\ 0<y\le1,\ x+y\le1\},
$$

then $(s(t),i(t))\in\mathbb T$ for every $t\ge0$.

No relation between $\beta$ and $u_{\max}$ is assumed. In the epidemic model, $0\le u_{\max}<\beta$ and $\gamma>0$.

## Sources

- Lorenzo Freddi, Dan Goreac, "Infinite horizon optimal control of a SIR epidemic under an ICU constraint", arXiv:2306.10513: Theorem 2.1 (invariance). <https://doi.org/10.48550/arXiv.2306.10513> Published version: Journal of Convex Analysis 31 (2024).
