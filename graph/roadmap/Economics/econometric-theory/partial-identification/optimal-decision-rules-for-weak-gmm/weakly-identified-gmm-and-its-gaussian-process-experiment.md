# Weakly identified GMM and its Gaussian process experiment

Let $X_1, \dots, X_n$ be independent and identically distributed with support $\mathcal X$, let $\Theta$ be a parameter space and $\phi : \mathcal X \times \Theta \to \mathbb R^k$ a known moment function, and let the structural parameter $\theta^*$ satisfy $E_P[\phi(X, \theta^*)] = 0$ under the data distribution $P$. An action $a$ in a set $\mathcal A$ incurs loss $L(a, \theta^*) \ge 0$.

*Weak identification.* The data distribution $P_{n,f}$ approaches a limit $P_0$ along a score $f$:

$$
\int [\sqrt n (dP_{n,f}^{1/2} - dP_0^{1/2}) - \tfrac12 f\, dP_0^{1/2}]^2 \to 0
$$

as $n \to \infty$. The *identified set* $\Theta_0 = \{\theta \in \Theta : E_{P_0}[\phi(X, \theta)] = 0\}$ is compact, contains at least two points, and contains $\theta^*$. The scores form a linear subspace $\mathcal T(P_0)$ of the mean-zero square-integrable functions under $P_0$, and those consistent with $\theta^*$ are

$$
\mathcal T_{\theta^*}(P_0) = \{ f \in \mathcal T(P_0) : E_{P_0}[f(X) \phi(X, \theta^*)] = 0 \}.
$$

The *finite-sample experiment* $\mathcal E^*_n$ observes $X_1, \dots, X_n$ from $P_{n,f}$, with parameters $(\theta^*, f)$, $\theta^* \in \Theta_0$, $f \in \mathcal T_{\theta^*}(P_0)$.

*The Gaussian process experiment.* Let

$$
\Sigma(\theta_1, \theta_2) = E_{P_0}[\phi(X, \theta_1) \phi(X, \theta_2)'],
$$

assumed continuous. Each score $f$ determines the mean function $m(\cdot) = E_{P_0}[f(X) \phi(X, \cdot)]$ on $\Theta_0$; let $\mathcal H$ be the set of these functions and $\mathcal H_{\theta^*} = \{ m \in \mathcal H : m(\theta^*) = 0 \}$. The experiment $\mathcal E^*_{GP}$ observes a Gaussian process $g(\cdot)$ on $\Theta_0$ with mean $m$ and known covariance $\Sigma$, with parameters $(\theta^*, m)$, $\theta^* \in \Theta_0$, $m \in \mathcal H_{\theta^*}$. Heuristically, $g$ is the limit of $g_n(\cdot) = n^{-1/2} \sum_{i} \phi(X_i, \cdot)$ under $P_{n,f}$.

*Finite identified set.* If $\Theta_0 = \{\theta_1, \dots, \theta_r\}$ and the $rk \times rk$ matrix $\Sigma = (\Sigma(\theta_i, \theta_j))_{i,j}$ is nonsingular, then $\mathcal H = \mathbb R^{rk}$, and $\mathcal E^*_{GP}$ observes $g = (g(\theta_1)', \dots, g(\theta_r)')' \sim N(m, \Sigma)$ with parameters $(\theta^*, m)$ such that the block $m(\theta^*)$ of $m$ is zero.

The quantile IV moment $\phi(X, \theta) = (\mathbf 1\{Y - \alpha - W'\beta \le 0\} - \tau) Z$ of the [instrumental quantile treatment effects model](../../nonseparable-and-quantile-models/instrumental-quantile-treatment-effects/ivqr-model.md) is the source's running example.

## Depends on

- [The instrumental quantile treatment effects model](../../nonseparable-and-quantile-models/instrumental-quantile-treatment-effects/ivqr-model.md)

## Proof depends on

None: this page defines objects.

## Sources

- I. Andrews and A. Mikusheva, "Optimal decision rules for weak GMM", *Econometrica* 90(2):715–748, 2022, <https://doi.org/10.3982/ECTA18678>: Section 2.1 (the moment model, equation (1), condition (2), the identified set, scores and Definition 1), Section 2.2 (equations (3)–(4) and Definition 2) and the finite-$\Theta$ special case on p. 722.
