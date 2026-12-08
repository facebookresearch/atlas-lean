# Onsager-type regression relation for the QSD

This page concerns a multi-species birth-and-death process whose rescaled paths follow an ODE with an attracting interior fixed point. It asks how the time-lagged covariances of the population under its quasi-stationary distribution (QSD) relate to the equal-time covariances and to the Jacobian of the ODE at that fixed point.

**Setting.** A $d$-species population $N^K(t) \in \mathbb{Z}_{\ge 0}^d$ jumps by $+e_j$ at rate $K B_j(n/K)$ and by $-e_j$ at rate $K D_j(n/K)$ from state $n$. Here $K$ is a scaling parameter, $e_j$ is the $j$-th unit vector, and $B = (B_1, \dots, B_d)$ and $D = (D_1, \dots, D_d)$ are the birth and death rate fields on $\mathbb{R}_{\ge 0}^d$. The rescaled process $N^K/K$ follows, over finite time horizons as $K \to \infty$, the ODE $\dot x = X(x) := B(x) - D(x)$. Assume (hypotheses H.1-H.8 of the source) that $B$ and $D$ are smooth with polynomially bounded second derivatives and vanish only at $0$, that $X$ has a unique globally attracting interior fixed point $x^*$ with $0$ repelling and $X$ pointing inward on the boundary, that the deterministic flow comes down from infinity in finite time, and that $\inf_j \partial_{x_j} B_j(0) > 0$ and $D_j(x) \ge \xi \max_\ell x_\ell$ for some constant $\xi > 0$. Then $0$ is absorbing, extinction occurs at a time of order $e^{\Theta(K)}$, and there is a unique quasi-stationary distribution $\nu_K$ (the law of the process conditioned on non-extinction). Let

$$M^* = DX(x^*), \qquad \mu^K = \int n\, d\nu_K(n), \qquad \Sigma^K_{pq}(\tau) = \mathbb{E}_{\nu_K}\bigl[(N^K_p(\tau) - \mu^K_p)(N^K_q(0) - \mu^K_q)\bigr],$$

where $DX(x^*)$ is the Jacobian matrix of $X$ at $x^*$, $\mu^K$ is the mean of $\nu_K$, $\mathbb{E}_{\nu_K}$ is the expectation for the process started with law $\nu_K$, and $p, q \in \{1, \dots, d\}$. Here $O(K^a)$ denotes a quantity (entrywise, for a matrix) bounded in absolute value by $C K^a$ for all $K$ larger than some $K_0$, and $\Theta(K)$ denotes a quantity between $C_1 K$ and $C_2 K$ for constants $C_1, C_2 > 0$.

**Theorem.** For every $\tau \ge 0$, $\Sigma^K(\tau) = e^{\tau M^*} \Sigma^K(0) + O(\sqrt K).$

Since $\Sigma^K(0)$ is invertible and of order $K$ (Proposition 2.9 and Corollary 2.8 of the source), this gives $e^{\tau M^*} = \Sigma^K(\tau)\Sigma^K(0)^{-1} + O(K^{-1/2})$ for fixed $\tau$.

## Expansion

The relation comes from Dynkin's formula applied under the quasi-stationary law. The mean drift of $N^K$ near $K x^*$ is $K X(N^K/K) \approx M^*(N^K - K x^*)$. Moment bounds for $\nu_K$ (Theorem 2.6: centered moments of order $2q$ are $O(K^q)$, Proposition 2.7: $\mu^K - Kx^* = O(1)$) make the quadratic Taylor remainder $O(1)$ per unit of order-$\sqrt K$ fluctuation. So $\frac{d}{d\tau}\Sigma^K(\tau) = M^*\Sigma^K(\tau) + O(\sqrt K)$, and Gronwall gives the matrix exponential.

## Sources

- J.-R. Chazottes, P. Collet, S. Martínez, S. Méléard, "Quasi-stationary distributions and resilience: what to get from a sample?" (2019), Section 1.2 (Theorem 1.1), <https://doi.org/10.48550/arXiv.1906.05635>.
