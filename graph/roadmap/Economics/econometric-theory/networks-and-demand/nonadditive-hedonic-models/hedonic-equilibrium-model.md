# Worker side of a competitive hedonic equilibrium with nonadditive heterogeneity

Jobs are indexed by a scalar attribute $z$ in a compact set $\tilde Z \subseteq \mathbb{R}$, a disamenity for workers, and $P(z)$ is a twice continuously differentiable equilibrium wage (price) function on $\tilde Z$. A worker with observed characteristics $x \in \tilde X \subseteq \mathbb{R}^{n_x}$ and a scalar unobserved heterogeneity term $\varepsilon \in \tilde E \subseteq \mathbb{R}$, independent of $x$, chooses $z$ to maximize the quasilinear utility $P(z) - U(z, x, \varepsilon)$. The densities $f_x$ and $f_\varepsilon$ are differentiable and strictly positive on the compact sets $\tilde X$ and $\tilde E$; $U$ is twice continuously differentiable on $\mathbb R\times\mathbb R^{n_x}\times\mathbb R$, every participating worker has a unique interior optimum, and $U_{z\varepsilon}(z,x,\varepsilon)<0$ for all real $z$ and $\varepsilon$ and all $x\in\tilde X$.

The *supply function* $z = s(x, \varepsilon)$ is the optimal choice. It satisfies the first-order condition

$$
P_z(s(x, \varepsilon)) - U_z(s(x, \varepsilon), x, \varepsilon) = 0,
$$

At a point where $\varepsilon$ is interior to $\tilde E$ and the optimum is nondegenerate, $P_{zz}(s(x, \varepsilon)) - U_{zz}(s(x, \varepsilon), x, \varepsilon) \neq 0$, the implicit function theorem gives the source's formula (2.2), $\partial s(x, \varepsilon)/\partial\varepsilon = U_{z\varepsilon}(s(x, \varepsilon), x, \varepsilon) / \{P_{zz}(s(x, \varepsilon)) - U_{zz}(s(x, \varepsilon), x, \varepsilon)\}$; the second-order condition at the interior maximum gives $P_{zz} - U_{zz} \le 0$, so this denominator is negative and $\partial s/\partial\varepsilon > 0$ there, since $U_{z\varepsilon} < 0$. For fixed $x$, the two optimality inequalities and the sign of $U_{z\varepsilon}$ give monotonicity in $\varepsilon$; the first-order condition rules out equal choices at distinct $\varepsilon$. Thus $s(x,\cdot)$ is strictly increasing and has an inverse on its image, even if the denominator in (2.2) vanishes at some types.

The data of a single market are the price function $P$ and the joint distribution of $(z, x)$ among workers.

## Depends on

None: the definition uses only standard probability and linear-algebra notation (random variables, conditional distributions and expectations, Euclidean vectors).

## Proof depends on

None: the argument uses the first- and second-order conditions, the implicit function theorem and the mixed derivative sign.

## Sources

- J. J. Heckman, R. L. Matzkin and L. Nesheim, "Nonparametric identification and estimation of nonadditive hedonic models", *Econometrica* 78(5):1569–1591, 2010, <https://doi.org/10.3982/ECTA6388>: Section 2 (the worker's problem, the maintained assumptions, equation (2.1), (2.2), p. 1573, and the statement that $s$ is strictly monotonic in $\varepsilon$).
