# Contact process on a homogeneous tree

Let $n\ge 2$ be an integer and let $T$ be an infinite tree in which each vertex has $n+1$ neighbours. Choose a root $\rho$ and an infection rate $\lambda>0$. Use independent rate-one Poisson clocks at the vertices and independent rate-$\lambda$ Poisson clocks on the oriented edges. A vertex clock clears the infection at that vertex. An edge clock transmits infection only when its tail is infected and its head is healthy.

Write $\xi(t)$ for the set of infected vertices at time $t\ge 0$, $P^\rho_\lambda$ for the law when $\xi(0)=\{\rho\}$, and $p_\lambda(t)=P^\rho_\lambda(\rho\in\xi(t))$. The four survival thresholds used here are

$$
\begin{aligned}
\lambda_1&=\inf\{\lambda>0:P^\rho_\lambda(\xi(t)\ne\varnothing\text{ for all }t\ge 0)>0\},\\
\lambda_a&=\inf\{\lambda>0:P^\rho_\lambda(\rho\in\xi(t)\text{ for arbitrarily large }t)>0\},\\
\lambda_b&=\inf\{\lambda>0:\limsup_{t\to\infty}p_\lambda(t)>0\},\\
\lambda_2&=\inf\{\lambda>0:\liminf_{t\to\infty}p_\lambda(t)>0\}.
\end{aligned}
$$

The thresholds satisfy $\lambda_1\le\lambda_a\le\lambda_b\le\lambda_2$. The process is attractive: with the same clocks, inclusion of the initial infected sets is preserved at all times. It is also monotone in the infection rate: when $0<\lambda\le\lambda'$, use the same recovery clocks and obtain the rate-$\lambda$ infection arrows by thinning the rate-$\lambda'$ arrows. Starting from the same set, the infected set at rate $\lambda$ then stays inside the one at rate $\lambda'$.

## Depends on

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)

## Sources

- R. Pemantle, [*The Contact Process on Trees*](https://doi.org/10.1214/aop/1176989541), *Annals of Probability* 20 (1992), 2089–2116, §1 (graphical representation, attractiveness and Definitions 1.1) and §2 (tree convention).
