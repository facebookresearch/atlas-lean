# Worker side of a competitive hedonic equilibrium with nonadditive heterogeneity

Jobs are indexed by a scalar attribute $z$ in a compact set $\tilde Z \subseteq \mathbb{R}$, a disamenity for workers, and the equilibrium wage (price) function $P$ is a real function, twice continuously differentiable on $\tilde Z$. A worker has observed characteristics $x$ in a compact set $\tilde X \subseteq \mathbb{R}^n$ and a scalar unobserved term $\varepsilon$ in a compact set $\tilde E \subseteq \mathbb{R}$, and chooses $z \in \tilde Z$ to maximize the quasilinear utility $P(z) - U(z, x, \varepsilon)$. Here $U$ is twice continuously differentiable on $\mathbb{R} \times \mathbb{R}^n \times \mathbb{R}$, with $U_{z\varepsilon}(z, x, \varepsilon) < 0$ for all real $z$ and $\varepsilon$ and all $x \in \tilde X$. Every worker of $\tilde X \times \tilde E$ participates and has a unique optimum in $\tilde Z$, which lies in the interior of $\tilde Z$. The law of $(x, \varepsilon)$ is the product of the laws with densities $f_x$ on $\tilde X$ and $f_\varepsilon$ on $\tilde E$, which are differentiable and strictly positive there and integrate to $1$.

The *supply function* $s(x, \varepsilon)$ is the optimal choice on $\tilde X \times \tilde E$, and $0$ elsewhere. It has these properties:

- the first-order condition $P_z(s(x, \varepsilon)) - U_z(s(x, \varepsilon), x, \varepsilon) = 0$ holds on $\tilde X \times \tilde E$;
- for each $x \in \tilde X$, $s(x, \cdot)$ is strictly increasing, hence injective, on $\tilde E$;
- for each $x \in \tilde X$ and each $\varepsilon$ interior to $\tilde E$ where $D = P_{zz}(s(x, \varepsilon)) - U_{zz}(s(x, \varepsilon), x, \varepsilon)$ is nonzero, $D < 0$, and $s(x, \cdot)$ is differentiable at $\varepsilon$ with derivative $U_{z\varepsilon}(s(x, \varepsilon), x, \varepsilon)/D$, which is positive.

The map $(x, \varepsilon) \mapsto (s(x, \varepsilon), x)$ is almost everywhere measurable for the worker law. Its pushforward of that law is the joint distribution $\mu$ of the chosen attribute and observed characteristics. The worker side of the model consists of the triple $(s, P, \mu)$; the data of a single market are $(P, \mu)$.

## Sources

- J. J. Heckman, R. L. Matzkin and L. Nesheim, [*Nonparametric identification and estimation of nonadditive hedonic models*](https://onlinelibrary.wiley.com/doi/10.3982/ECTA6388), *Econometrica* 78(5):1569–1591, 2010, Section 2 (the worker's problem, the maintained assumptions, equation (2.1) and the statement that $s$ is strictly monotonic in $\varepsilon$) (not read; unverified).
