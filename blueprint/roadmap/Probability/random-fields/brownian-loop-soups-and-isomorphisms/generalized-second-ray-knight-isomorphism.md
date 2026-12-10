# Generalized second Ray–Knight theorem on finite graphs

For a recurrent continuous-time symmetric random walk on a finite connected weighted graph stopped at the inverse local time $\tau_t$ at a reference vertex $x_0$, adding the occupation-time field to half the square of an independent GFF pinned at $x_0$ equals half the square of the GFF shifted by $\sqrt{2t}$.

Let $G = (V, E, c)$ be a finite connected simple graph with symmetric positive edge conductances $c_{xy} = c_{yx} > 0$, and fix a reference vertex $x_0 \in V$. Let $(X_u)_{u \ge 0}$ be the recurrent continuous-time symmetric Markov chain on $V$ started at $X_0 = x_0$ with generator $(\Delta_G f)(x) = \sum_{y \sim x} c_{xy}(f(y) - f(x))$, local time $L_u^x := \int_0^u \mathbf{1}_{\{X_r = x\}}\,dr$, and right-continuous inverse local time at $x_0$,

$$
\tau_t := \inf\bigl\{u \ge 0 : L_u^{x_0} > t\bigr\}, \qquad t > 0.
$$

Let $h = (h(x))_{x \in V}$ be an independent discrete Gaussian free field on $G$ with Dirichlet boundary $\partial V = \{x_0\}$ (so $h(x_0) = 0$ and $\operatorname{Cov}(h(x), h(y)) = G_{V \setminus \{x_0\}}(x, y)$). Then for every $t > 0$, we have the identity in law on $\mathbb{R}^V$:

$$
\left(L_{\tau_t}^x + \frac{1}{2} h(x)^2\right)_{x \in V} \stackrel{d}{=} \left(\frac{1}{2}\bigl(h(x) + \sqrt{2t}\bigr)^2\right)_{x \in V}.
$$

At $x = x_0$, both sides equal $t$ almost surely.

## Depends on

- [Discrete Gaussian free field on a finite graph with Dirichlet boundary](../gaussian-free-field/discrete-gaussian-free-field.md)

## Proof depends on

- [Discrete Gaussian free field on a finite graph with Dirichlet boundary](../gaussian-free-field/discrete-gaussian-free-field.md)
- [Eisenbaum's unconditioned isomorphism theorem](eisenbaum-isomorphism-theorem.md)
- [Green-function covariance of the discrete GFF](../gaussian-free-field/dgff-green-function-covariance.md)

## Sources

- N. Eisenbaum, H. Kaspi, M. B. Marcus, J. Rosen, and Z. Shi, *A Ray–Knight theorem for symmetric Markov processes*, Ann. Probab. 28 (2000), 1781–1796, [Project Euclid](https://doi.org/10.1214/aop/1019160507), Theorem 1.1.
- M. B. Marcus and J. Rosen, *Markov Processes, Gaussian Processes, and Local Times*, Cambridge Univ. Press (2006), [Cambridge University Press](https://doi.org/10.1017/CBO9780511617997), Theorem 8.2.2.
- A.-S. Sznitman, *Topics in Occupation Times and Gaussian Free Fields*, Zurich Lectures in Advanced Mathematics, European Mathematical Society (2012), [EMS Press](https://doi.org/10.4171/109), Chapter 2.
