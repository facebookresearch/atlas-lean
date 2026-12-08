# Fluctuation-dissipation relation for the QSD

This page concerns a multi-species birth-and-death process whose rescaled paths follow an ODE with an attracting interior fixed point. It asks how the equal-time covariances of the population under its quasi-stationary distribution (QSD) relate to the Jacobian at the fixed point and to the birth rates there, and what this gives for the resilience.

**Setting.** A $d$-species population $N^K(t) \in \mathbb{Z}_{\ge 0}^d$ jumps by $+e_j$ at rate $K B_j(n/K)$ and by $-e_j$ at rate $K D_j(n/K)$ from state $n$. Here $K$ is a scaling parameter, $e_j$ is the $j$-th unit vector, and $B = (B_1, \dots, B_d)$ and $D = (D_1, \dots, D_d)$ are the birth and death rate fields on $\mathbb{R}_{\ge 0}^d$. The rescaled process $N^K/K$ follows, over finite time horizons as $K \to \infty$, the ODE $\dot x = X(x) := B(x) - D(x)$. Assume (hypotheses H.1-H.8 of the source) that $B$ and $D$ are smooth with polynomially bounded second derivatives and vanish only at $0$, that $X$ has a unique globally attracting interior fixed point $x^*$ with $0$ repelling and $X$ pointing inward on the boundary, that the deterministic flow comes down from infinity in finite time, and that $\inf_j \partial_{x_j} B_j(0) > 0$ and $D_j(x) \ge \xi \max_\ell x_\ell$ for some constant $\xi > 0$. Then $0$ is absorbing, extinction occurs at a time of order $e^{\Theta(K)}$, and there is a unique quasi-stationary distribution $\nu_K$ (the law of the process conditioned on non-extinction). Let

$$M^* = DX(x^*), \qquad \mu^K = \int n\, d\nu_K(n), \qquad \Sigma^K_{pq} = \int (n_p - \mu^K_p)(n_q - \mu^K_q)\, d\nu_K(n),$$

where $DX(x^*)$ is the Jacobian matrix of $X$ at $x^*$, $\mu^K$ is the mean of $\nu_K$, $\Sigma^K$ is the covariance matrix of $\nu_K$, $p, q \in \{1, \dots, d\}$, and $(M^*)^{\mathsf T}$ is the transpose of $M^*$. All spectral values of $M^*$ have negative real part, and the **engineering resilience** is $\rho^* = -\sup\{\operatorname{Re} z : z \in \operatorname{Sp}(M^*)\} > 0$, where $\operatorname{Sp}(M^*)$ is the set of eigenvalues of $M^*$. Here $O(K^a)$ denotes a quantity (entrywise, for a matrix) bounded in absolute value by $C K^a$ for all $K$ larger than some $K_0$, and $\Theta(K)$ denotes a quantity between $C_1 K$ and $C_2 K$ for constants $C_1, C_2 > 0$.

**Theorem.** With $\mathcal D^K$ the diagonal matrix $\mathcal D^K_{pp} = K B_p(x^*) = K D_p(x^*)$, $M^* \Sigma^K + \Sigma^K (M^*)^{\mathsf T} + 2\mathcal D^K = O(\sqrt K).$

For one species ($d = 1$) this determines the resilience:

$$\rho^* = \frac{K\bigl(B(x^*) + D(x^*)\bigr)}{2\Sigma^K} + O(K^{-1/2}).$$

## Expansion

The relation comes from Dynkin's formula applied under the quasi-stationary law. Apply the generator to $n_p n_q$. The drift contributes $M^*\Sigma + \Sigma (M^*)^{\mathsf T}$, and the jump noise contributes $\operatorname{diag}(K(B_p + D_p))$ evaluated near $x^*$, which equals $2\mathcal D^K$ to leading order. Stationarity of $\nu_K$ up to the exponentially small killing rate makes the sum vanish to the stated order. For $d \ge 2$ the Lyapunov equation does not determine a non-symmetric $M^*$ from $\Sigma^K$ and $\mathcal D^K$, which is why the lagged covariances of the [Onsager-type regression relation for the QSD](onsager-type-regression-relation-for-the-qsd.md) are needed.

## Sources

- J.-R. Chazottes, P. Collet, S. Martínez, S. Méléard, "Quasi-stationary distributions and resilience: what to get from a sample?" (2019), Section 1.3 (Theorem 1.2), <https://doi.org/10.48550/arXiv.1906.05635>.
