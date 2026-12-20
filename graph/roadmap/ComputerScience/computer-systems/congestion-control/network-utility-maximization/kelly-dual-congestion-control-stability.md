# Global stability of Kelly's dual shadow-price congestion control algorithm

In Kelly's dual congestion control dynamics, link shadow prices evolve proportionally to excess demand while sources set rates inversely to aggregate path prices, converging globally to the unique maximizer of the dual Lyapunov function.

In the [Kelly NUM model](network-utility-maximization-primal-and-dual.md) with weights $w_r > 0$, gain $\kappa > 0$, and for each link $j \in J$ a continuous, strictly increasing supply function $q_j : [0, \infty) \to [0, \infty)$ with $q_j(0) = 0$, consider the *dual congestion-control ODEs*

$$
\frac{d}{dt} \mu_j(t) = \kappa \left( \sum_{r : j \in r} x_r(t) - q_j(\mu_j(t)) \right), \qquad x_r(t) = \frac{w_r}{\sum_{k \in r} \mu_k(t)}
$$

for $j \in J$ and initial prices $\mu(0) \in (0, \infty)^{|J|}$. Define the dual objective

$$
\mathcal{V}(\mu) = \sum_{r \in R} w_r \log\!\left(\sum_{j \in r} \mu_j\right) - \sum_{j \in J} \int_0^{\mu_j} q_j(\eta)\,d\eta.
$$

**Theorem (Kelly–Maulloo–Tan, Theorem 3).** Assume every route is nonempty and every link lies on at least one route (so $\mathcal{V}$ is strictly concave on $(0, \infty)^{|J|}$ with a unique interior maximizer $\bar{\mu}$). Then $-\mathcal{V}(\mu)$ is a strict Lyapunov function for the dual ODE system: $\frac{d}{dt}\mathcal{V}(\mu(t)) > 0$ for every $\mu(t) \ne \bar{\mu}$, and every positive trajectory converges globally to $\bar{\mu}$. Moreover, choosing $q_j(\eta)$ to approximate the step capacity $C_j \mathbf{1}_{\eta > 0}$ (for example $q_j(\eta) = C_j \eta / (\eta + \varepsilon)$ as $\varepsilon \to 0^+$) makes maximizing $\mathcal{V}$ arbitrarily approximate the optimization problem $\mathrm{DUAL}(A, C; w)$ (whose dual maximizer need not be unique in general).

## Proof sketch

Differentiating $\mathcal{V}$ gives

$$
\frac{\partial \mathcal{V}}{\partial \mu_j} = \sum_{r : j \in r} \frac{w_r}{\sum_{k \in r} \mu_k} - q_j(\mu_j) = \sum_{r : j \in r} x_r - q_j(\mu_j).
$$

Therefore along any trajectory $\mu(t) > 0$,

$$
\frac{d}{dt} \mathcal{V}(\mu(t)) = \sum_{j \in J} \frac{\partial \mathcal{V}}{\partial \mu_j} \frac{d\mu_j}{dt} = \kappa \sum_{j \in J} \left( \sum_{r : j \in r} x_r(t) - q_j(\mu_j(t)) \right)^2 \ge 0,
$$

with equality if and only if $\nabla \mathcal{V}(\mu(t)) = 0$, i.e., $\mu(t) = \bar{\mu}$. Strict concavity of $\mathcal{V}$ (each $q_j$ is strictly increasing, so $-\int_0^{\mu_j} q_j(\eta)\,d\eta$ is strictly concave in $\mu_j$) guarantees uniqueness and global asymptotic stability of $\bar{\mu}$.

## Depends on

- [Kelly network utility maximization primal and dual decomposition](network-utility-maximization-primal-and-dual.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Proof depends on

- [Kelly network utility maximization primal and dual decomposition](network-utility-maximization-primal-and-dual.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Sources

- F. P. Kelly, A. K. Maulloo and D. K. H. Tan, "Rate Control for Communication Networks: Shadow Prices, Proportional Fairness and Stability", *Journal of the Operational Research Society* 49(3):237–252, 1998, [doi:10.1057/palgrave.jors.2600523](https://doi.org/10.1057/palgrave.jors.2600523), Section "A dual algorithm", Equations (9)–(11) and Theorem 3.
- S. H. Low and D. E. Lapsley, "Optimization Flow Control—I: Basic Algorithm and Convergence", *IEEE/ACM Transactions on Networking* 7(6):861–874, 1999, [doi:10.1109/90.811451](https://doi.org/10.1109/90.811451), Sections II–III.
