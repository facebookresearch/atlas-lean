# Worker side of a competitive hedonic equilibrium with nonadditive heterogeneity

Jobs are indexed by a scalar attribute $z$ in a compact set $\tilde Z \subseteq \mathbb{R}$, a disamenity for workers, and $P(z)$ is a twice continuously differentiable equilibrium wage (price) function on $\tilde Z$. A worker with observed characteristics $x \in \tilde X \subseteq \mathbb{R}^{n_x}$ and a scalar unobserved heterogeneity term $\varepsilon \in \tilde E \subseteq \mathbb{R}$, independent of $x$, chooses $z$ to maximize the quasilinear utility $P(z) - U(z, x, \varepsilon)$. The densities $f_x$ and $f_\varepsilon$ are differentiable and strictly positive on the compact sets $\tilde X$ and $\tilde E$; $U$ is twice continuously differentiable, every participating worker has a unique interior optimum, and $U_{z\varepsilon} < 0$.

The *supply function* $z = s(x, \varepsilon)$ is the optimal choice. It satisfies the first-order condition

$$
P_z(s(x, \varepsilon)) - U_z(s(x, \varepsilon), x, \varepsilon) = 0,
$$

By the implicit function theorem, $\partial s(x, \varepsilon)/\partial\varepsilon = U_{z\varepsilon}(s(x, \varepsilon), x, \varepsilon) / \{P_{zz}(s(x, \varepsilon)) - U_{zz}(s(x, \varepsilon), x, \varepsilon)\}$; the source concludes that $\partial s/\partial\varepsilon > 0$, since $U_{z\varepsilon} < 0$ and the denominator is negative at the interior optimum, so $s$ is strictly increasing in $\varepsilon$ and invertible in $\varepsilon$.

The data of a single market are the price function $P$ and the joint distribution of $(z, x)$ among workers.

## Depends on

None: the definition uses only standard probability and linear-algebra notation (random variables, conditional distributions and expectations, Euclidean vectors).

## Proof depends on

None: the first-order condition (2.1), the derivative (2.2) and the monotonicity of $s$ in $\varepsilon$ are stated as in the source (Section 2).

## Sources

- J. J. Heckman, R. L. Matzkin and L. Nesheim, "Nonparametric identification and estimation of nonadditive hedonic models", *Econometrica* 78(5):1569–1591, 2010, <https://doi.org/10.3982/ECTA6388>: Section 2 (the worker's problem, the maintained assumptions, equation (2.1) and the statement that $s$ is strictly monotonic in $\varepsilon$).
