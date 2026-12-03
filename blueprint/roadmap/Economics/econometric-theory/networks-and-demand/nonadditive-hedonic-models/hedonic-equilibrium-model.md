# Worker side of a competitive hedonic equilibrium with nonadditive heterogeneity

Jobs are indexed by a scalar attribute $z$ in a compact interval $\tilde Z \subseteq \mathbb{R}$, a disamenity for workers, and $P(z)$ is a twice continuously differentiable equilibrium wage (price) function on $\tilde Z$. A worker with observed characteristics $x \in \tilde X \subseteq \mathbb{R}^{n_x}$ and a scalar unobserved heterogeneity term $\varepsilon \in \tilde E \subseteq \mathbb{R}$, independent of $x$, chooses $z$ to maximize the quasilinear utility $P(z) - U(z, x, \varepsilon)$. The densities $f_x$ and $f_\varepsilon$ are differentiable and strictly positive on the compact sets $\tilde X$ and $\tilde E$, with $\tilde E$ an interval; $U$ is twice continuously differentiable, every participating worker has a unique interior optimum, and $U_{z\varepsilon} < 0$.

The *supply function* $z = s(x, \varepsilon)$ is the optimal choice. It satisfies the first-order condition

$$
P_z(s(x, \varepsilon)) - U_z(s(x, \varepsilon), x, \varepsilon) = 0,
$$

because $z = s(x, \varepsilon)$ is an interior maximizer of the differentiable function $\phi(t) = P(t) - U(t, x, \varepsilon)$: for small $h > 0$, $(\phi(z + h) - \phi(z))/h \le 0$ and $(\phi(z - h) - \phi(z))/(-h) \ge 0$, and letting $h \to 0$ gives $\phi'(z) \le 0 \le \phi'(z)$.

The supply function is strictly increasing in $\varepsilon$. Let $\varepsilon < \varepsilon'$ in $\tilde E$, $z = s(x, \varepsilon)$ and $z' = s(x, \varepsilon')$, and let $h(t) = U(t, x, \varepsilon') - U(t, x, \varepsilon)$ on $\tilde Z$. For each $t$, the mean value theorem applied to $\eta \mapsto U_z(t, x, \eta)$ on $[\varepsilon, \varepsilon']$ gives

$$
h'(t) = U_z(t, x, \varepsilon') - U_z(t, x, \varepsilon) = U_{z\varepsilon}(t, x, \eta_t)(\varepsilon' - \varepsilon) < 0
$$

for some $\eta_t$, since $U_{z\varepsilon} < 0$. Optimality of $z$ at $\varepsilon$ and of $z'$ at $\varepsilon'$ gives $P(z') - P(z) \le U(z', x, \varepsilon) - U(z, x, \varepsilon)$ and $P(z') - P(z) \ge U(z', x, \varepsilon') - U(z, x, \varepsilon')$, hence $h(z') \le h(z)$. If $z' < z$, the mean value theorem applied to $h$ on $[z', z]$ would give $h(z) - h(z') = h'(c)(z - z') < 0$, a contradiction; so $z' \ge z$. If $z' = z$, the first-order conditions at $\varepsilon$ and $\varepsilon'$ would give

$$
h'(z) = U_z(z, x, \varepsilon') - U_z(z, x, \varepsilon) = P_z(z) - P_z(z) = 0,
$$

contradicting $h'(z) < 0$. Hence $z' > z$.

The data of a single market are the price function $P$ and the joint distribution of $(z, x)$ among workers.

## Depends on

None: the definition uses only standard probability and linear-algebra notation (random variables, conditional distributions and expectations, Euclidean vectors).

## Proof depends on

- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md): applied in $\varepsilon$ to $U_z(t, x, \cdot)$, to sign $h'$, and in $z$ to $h$, to compare $h(z)$ and $h(z')$.

The first-order condition is proved on the page by the two-sided difference-quotient argument (Fermat's rule), using only that $\phi$ is differentiable at $z$, which holds as $P$ and $U$ are continuously differentiable. The argument uses no integral. The source assumes only that $\tilde Z$ and $\tilde E$ are compact (its example is $\tilde Z = [0, 1]$); the argument needs the segments $[\varepsilon, \varepsilon']$ and $[z', z]$ to lie in them, so the page states the stronger hypothesis that they are compact intervals, and its monotonicity claim is proved under that hypothesis only. The source states the derivative formula

$$
\partial s / \partial \varepsilon = U_{z\varepsilon} / (P_{zz} - U_{zz})
$$

by the implicit function theorem; the page does not state it, as it needs a strict second-order condition that the maintained assumptions do not give.

## Sources

- J. J. Heckman, R. L. Matzkin and L. Nesheim, "Nonparametric identification and estimation of nonadditive hedonic models", *Econometrica* 78(5):1569–1591, 2010, <https://doi.org/10.3982/ECTA6388>: Section 2 (the worker's problem, the maintained assumptions, equation (2.1) and the statement that $s$ is strictly monotonic in $\varepsilon$).
