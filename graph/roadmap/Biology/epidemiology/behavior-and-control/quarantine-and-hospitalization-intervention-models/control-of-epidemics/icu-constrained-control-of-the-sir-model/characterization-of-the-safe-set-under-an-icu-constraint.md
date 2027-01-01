# Characterization of the safe set under an ICU constraint

Let $\beta$, $\gamma$ and $i_M$ be real numbers with $\beta>0$ and $\gamma>0$: the transmission rate, the recovery rate and the ICU capacity. The [safe set](safe-set.md) $\mathcal A$ consists of the initial states $(s_0,i_0)$ in the [invariant triangle](triangle.md) $\mathbb T=\{(x,y):\ 0<x\le1,\ 0<y\le1,\ x+y\le1\}$ for which the uncontrolled system ($u\equiv0$)

$$
\dot s=-\beta\,s\,i,\qquad \dot i=\beta\,s\,i-\gamma\,i,\qquad s(0)=s_0,\quad i(0)=i_0
$$

has a [trajectory](is-solution.md) $(s,i)$ with $i(t)\le i_M$ for all $t\ge0$. Here the susceptible and infectious densities $s$ and $i$ are continuous on $[0,\infty)$ and satisfy the integrated equations (the Carathéodory sense). Then

$$
\mathcal A=\{(s_0,i_0)\in\mathbb T:\ 0<i_0\le\Phi_0(s_0)\},
$$

where $\sigma_0=\gamma/\beta$ is the [herd-immunity threshold](threshold.md) and $\Phi_0$ is the [boundary curve](boundary.md)

$$
\Phi_0(x)=\begin{cases} i_M, & x<\sigma_0,\\ \sigma_0+i_M-x+\sigma_0\log(x/\sigma_0), & x\ge\sigma_0.\end{cases}
$$

In the epidemic model $0<i_M<1$, but the equality holds for every real $i_M$. For $i_M\le0$ both sides are empty.

## Sources

- Lorenzo Freddi, Dan Goreac, "Infinite horizon optimal control of a SIR epidemic under an ICU constraint", arXiv:2306.10513: Lemma 2.3 (integro-differential identity), Definition 3.1 and Theorem 3.3 (safe set). <https://doi.org/10.48550/arXiv.2306.10513> Published version: Journal of Convex Analysis 31 (2024).
