# Lower bounds for non-convex stochastic optimization

Arjevani, Carmon, Duchi, Foster, Srebro and Woodworth proved that stochastic gradient methods are worst-case optimal for finding approximate stationary points of smooth nonconvex functions: order epsilon to the minus four stochastic gradient queries are necessary.

**Theorem (Arjevani–Carmon–Duchi–Foster–Srebro–Woodworth, 2023).** For $\Delta, L, \sigma > 0$, let $\mathcal{F}(\Delta, L)$ be the class of functions $F : \mathbb{R}^d \to \mathbb{R}$, over all dimensions $d$, with $L$-Lipschitz gradient and $F(0) - \inf F \le \Delta$. A stochastic first-order oracle for $F$ answers a query $x$ with an independent sample $g(x, \xi)$ satisfying $\mathbb{E}g(x, \xi) = \nabla F(x)$ and $\mathbb{E}\|g(x, \xi) - \nabla F(x)\|^2 \le \sigma^2$. There is an absolute constant $c > 0$ such that for every $0 < \varepsilon \le c\sqrt{L\Delta}$, every (randomized) algorithm, and some $F \in \mathcal{F}(\Delta, L)$ in a sufficiently high dimension together with a valid oracle, the number of oracle queries needed to output a point $x$ with $\mathbb{E}\|\nabla F(x)\| \le \varepsilon$ is at least

$$
c\left(\frac{\Delta L\sigma^2}{\varepsilon^4} + \frac{\Delta L}{\varepsilon^2}\right).
$$

If in addition the oracle is mean-squared smooth, $\mathbb{E}\|g(x, \xi) - g(y, \xi)\|^2 \le \bar L^2\|x - y\|^2$ with a shared sample $\xi$ for the two queries, the lower bound becomes $c\bigl(\frac{\Delta\bar L\sigma}{\varepsilon^3} + \frac{\sigma^2}{\varepsilon^2} + \frac{\Delta L}{\varepsilon^2}\bigr)$ for $\varepsilon$ below a threshold depending on $\sigma$, $\bar L$ and $\Delta$.

## Expansion

The hard function is a scaled copy of the Carmon–Duchi–Hinder–Sidford zero-chain function $\bar F_T(x) = -\Psi(1)\Phi(x_1) + \sum_{i=2}^T[\Psi(-x_{i-1})\Phi(-x_i) - \Psi(x_{i-1})\Phi(x_i)]$, whose gradient is large unless all $T$ coordinates are "discovered". The stochastic oracle reveals the next coordinate's gradient component only with probability $p = \min\{1, c\varepsilon^2/\sigma^2\}$ (the capped probability), multiplying the true component by $1/p$ to stay unbiased; its variance is $O(\varepsilon^2(1-p)/p) \le \sigma^2$. An algorithm then needs about $T/p$ queries to discover $T$ coordinates, and with the scaling $T \approx \Delta L/\varepsilon^2$ this gives $\Delta L\sigma^2/\varepsilon^4$; random rotations in high dimension prevent the algorithm from guessing coordinates. The mean-squared-smooth bound uses a modified oracle with correlated noise across queries sharing $\xi$.

Key unstated prerequisites needed before this node is ready for formalization:

- Zero-chain functions and the discovery argument for first-order methods.
- Probability-$p$ zero-respecting stochastic gradient oracles and their variance.
- Random orthogonal embeddings in high dimension to handle arbitrary query points.

## Depends on

- [Nonconvex SGD stationarity rate for smooth objectives](nonconvex-sgd-stationarity-rate.md)

## Proof depends on

- [Nonconvex SGD stationarity rate for smooth objectives](nonconvex-sgd-stationarity-rate.md)
- [Lower bounds for finding stationary points of smooth functions](lower-bounds-finding-stationary-points.md)

## Sources

- Y. Arjevani, Y. Carmon, J. C. Duchi, D. J. Foster, N. Srebro and B. Woodworth, "Lower bounds for non-convex stochastic optimization", Mathematical Programming 199(1–2) (2023), 165–214, [doi:10.1007/s10107-022-01822-7](https://doi.org/10.1007/s10107-022-01822-7) (main lower bounds for the bounded-variance and mean-squared-smooth oracles).
