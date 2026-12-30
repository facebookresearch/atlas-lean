# Characterization of the viable set under an ICU constraint

Let $\beta$, $\gamma$, $u_{\max}$ and $i_M$ be real numbers with $\gamma>0$ and $0\le u_{\max}<\beta$: the transmission rate, the recovery rate, the bound on the control and the ICU capacity. The [viable set](viable-set.md) $\mathcal B$ consists of the initial states $(s_0,i_0)$ in the [invariant triangle](triangle.md) $\mathbb T=\{(x,y):\ 0<x\le1,\ 0<y\le1,\ x+y\le1\}$ for which some [admissible control](is-admissible.md) $u$ with bound $u_{\max}$ has a [trajectory](is-solution.md) $(s,i)$ of

$$
\dot s=-(\beta-u)\,s\,i,\qquad \dot i=(\beta-u)\,s\,i-\gamma\,i,\qquad s(0)=s_0,\quad i(0)=i_0
$$

with $i(t)\le i_M$ for all $t\ge0$. Here $u:\mathbb R\to\mathbb R$ is Borel measurable with $0\le u(t)\le u_{\max}$ for every $t$, and the susceptible and infectious densities $s$ and $i$ are continuous on $[0,\infty)$ and satisfy the integrated equations (the Carathéodory sense). Then

$$
\mathcal B=\{(s_0,i_0)\in\mathbb T:\ 0<i_0\le\Phi_{\max}(s_0)\},
$$

where $\sigma=\gamma/(\beta-u_{\max})$ is the [immunity threshold under the constant control](threshold.md) $u_{\max}$ and $\Phi_{\max}$ is the [boundary curve](boundary.md)

$$
\Phi_{\max}(x)=\begin{cases} i_M, & x<\sigma,\\ \sigma+i_M-x+\sigma\log(x/\sigma), & x\ge\sigma.\end{cases}
$$

In the epidemic model $0<i_M<1$, but the equality holds for every real $i_M$. For $i_M\le0$ both sides are empty.

## Sources

- Lorenzo Freddi, Dan Goreac, "Infinite horizon optimal control of a SIR epidemic under an ICU constraint", arXiv:2306.10513: Lemma 2.3 (integro-differential identity), Definition 3.1 and Theorem 3.2 (viable set). <https://doi.org/10.48550/arXiv.2306.10513> Published version: Journal of Convex Analysis 31 (2024).
