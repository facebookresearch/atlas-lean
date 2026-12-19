# The delay bound

Let $R$ and $R^*$ be the input and output [cumulative flows](network-calculus-arrival-curves-service-curves-a/is-cumulative-flow.md) of a system: nondecreasing functions from $[0, \infty)$ to $[0, \infty)$ with $R(0) = R^*(0) = 0$. Assume that $R$ has the [arrival curve](arrival-curves.md) $\alpha$, a nondecreasing function $[0,\infty)\to[0,\infty)$ with $R(t) - R(s) \le \alpha(t - s)$ for all $s \le t$, and that the system offers the [service curve](service-curves.md) $\beta$, a nondecreasing function $[0,\infty)\to[0,\infty)$ with $\beta(0) = 0$ and $R^*(t) \ge (R \otimes \beta)(t)$ for all $t$, where $\otimes$ is the [min-plus convolution](network-calculus-arrival-curves-service-curves-a/min-plus-conv.md). $(R\otimes\beta)(t)=\inf_{0\le s\le t}(R(t-s)+\beta(s))$. Then the [virtual delay](network-calculus-arrival-curves-service-curves-a/delay.md) $d(t) = \inf\{\tau \ge 0 : R(t) \le R^*(t + \tau)\}$ satisfies

$$d(t) \le h(\alpha, \beta) \qquad \text{for all } t \ge 0,$$

where $h(\alpha, \beta) = \sup_{s \ge 0} \inf\{\tau \ge 0 : \alpha(s) \le \beta(s + \tau)\}$ is the [horizontal deviation](network-calculus-arrival-curves-service-curves-a/hdev.md), both infima and the supremum taken in $[0, \infty]$, with the infimum of the empty set equal to $+\infty$. Causality, $R^* \le R$, is not assumed.

## Sources

- J.-Y. Le Boudec and P. Thiran, *Network Calculus: A Theory of Deterministic Queuing Systems for the Internet*, Lecture Notes in Computer Science 2050, Springer, 2001; online version of 2022, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>, whose numbering is used here, Section 1.4.1, Theorem 1.4.2 with its proof.
