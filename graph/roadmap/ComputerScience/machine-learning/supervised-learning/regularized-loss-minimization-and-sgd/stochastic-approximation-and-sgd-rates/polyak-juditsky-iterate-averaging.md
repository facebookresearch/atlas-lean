# Polyak-Juditsky averaging attains the optimal asymptotic covariance

Averaging the iterates of slowly decaying linear stochastic approximation achieves the asymptotic covariance A^{-1} S A^{-T}, the smallest among matrix-gain recursions, without knowing the matrix A.

**Theorem (Polyak–Juditsky averaging).** Let $A \in \mathbb{R}^{d \times d}$ be a matrix all of whose eigenvalues have positive real part, $b \in \mathbb{R}^d$ and $x^* = A^{-1} b$. Consider

$$
x_{t+1} = x_t - \gamma_t \bigl( A x_t - b + \xi_{t+1} \bigr), \qquad \bar x_t = \frac{1}{t} \sum_{i=0}^{t-1} x_i ,
$$

where $(\xi_t)$ is a martingale-difference sequence with $\mathbb{E}[\xi_{t+1} \xi_{t+1}^\top \mid \mathcal{F}_t] \to S$ in probability, uniformly bounded conditional second moments and a Lindeberg-type uniform integrability condition, and where the steps $\gamma_t > 0$ satisfy $\gamma_t \to 0$ and $(\gamma_t - \gamma_{t+1}) / \gamma_t = o(\gamma_t)$ (for instance $\gamma_t = \gamma (t+1)^{-\beta}$ with $\gamma > 0$ and $0 < \beta < 1$). Then $\bar x_t \to x^*$ almost surely and

$$
\sqrt{t} \, (\bar x_t - x^*) \xrightarrow{\;d\;} N\bigl( 0, \, A^{-1} S A^{-\top} \bigr).
$$

Optimality is meant in the following sense. For a gain matrix $\Gamma$ such that all eigenvalues of $\Gamma A - \frac12 I$ have positive real part, the recursion $x_{t+1} = x_t - t^{-1} \Gamma ( A x_t - b + \xi_{t+1} )$, $t \ge 1$, satisfies $\sqrt t (x_t - x^*) \to N(0, V_\Gamma)$, and $V_\Gamma \succeq A^{-1} S A^{-\top}$ in the positive semidefinite order, with equality for $\Gamma = A^{-1}$. Averaging attains this bound without access to $A$. The comparison is within this class of recursions; it is not a lower bound for arbitrary procedures, since an algorithm told $A$ and $b$ could output $x^*$ directly.

## Expansion

Writing the error recursion as a linear system driven by the noise, one shows that $\sqrt t (\bar x_t - x^*)$ equals $-A^{-1}$ times the normalized sum of the noise up to terms that vanish in probability, using summation by parts and the slow decay of $\gamma_t$; the martingale central limit theorem then gives the law. The comparison with matrix gains solves the Lyapunov equation for $V_\Gamma$ and checks that $V_\Gamma - A^{-1} S A^{-\top}$ is positive semidefinite. Pages needed: the linear error recursion and its product matrices, the summation-by-parts identity relating $\bar x_t$ to averaged noise, the negligibility of the remainder, the martingale central limit theorem, and the Lyapunov-equation comparison.

## Depends on

- [Convergence of stochastic gradient descent](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/integral-sgd-average-sub-le.md)

## Proof depends on

- [Convergence of stochastic gradient descent](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/integral-sgd-average-sub-le.md)

## Sources

- B. T. Polyak and A. B. Juditsky, *Acceleration of stochastic approximation by averaging*, SIAM Journal on Control and Optimization 30(4), 838-855, 1992, Theorems 1 and 2. <https://doi.org/10.1137/0330046>
