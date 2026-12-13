# The backlog bound

Let $R$ and $R^*$ be [cumulative flows](network-calculus-arrival-curves-service-curves-a/is-cumulative-flow.md), the input and output of a system: wide-sense increasing functions $[0,\infty)\to[0,\infty)$ with $R(0)=R^*(0)=0$ (no continuity, and no causality $R^*\le R$, is assumed). Let $\alpha:[0,\infty)\to[0,\infty)$ be an [arrival curve](arrival-curves.md) of $R$: $\alpha$ is wide-sense increasing and $R(t)-R(s)\le\alpha(t-s)$ for all $s\le t$; in particular $\alpha$ is finite. Let $\beta:[0,\infty)\to[0,\infty)$ be a [service curve](service-curves.md) offered to the flow: $\beta$ is wide-sense increasing, $\beta(0)=0$ and $R^*(t)\ge\inf_{0\le s\le t}\{R(t-s)+\beta(s)\}$ for all $t$. Then for every $t\ge0$ the [backlog](network-calculus-arrival-curves-service-curves-a/backlog.md) satisfies

$$
R(t) \dot- R^*(t) \le \sup_{s \ge 0} \{ \alpha(s) \dot- \beta(s) \} = v(\alpha, \beta),
$$

where $x \dot- y = \max(x - y, 0)$ and the supremum, the [vertical deviation](network-calculus-arrival-curves-service-curves-a/vdev.md) between the two curves, is taken in $[0, \infty]$.

## Sources

- J.-Y. Le Boudec and P. Thiran, *Network Calculus: A Theory of Deterministic Queuing Systems for the Internet*, Lecture Notes in Computer Science 2050, Springer, 2001; online version of 2022, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>, whose numbering is used here, Section 1.4.1, Theorem 1.4.1 with its proof. Causality $R^* \le R$ is not needed.
