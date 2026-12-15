# Monotonicity and directional concavity of the multilinear extension

For a monotone submodular function $f$ with nonnegative values, all second partial derivatives of its multilinear extension $F$ are nonpositive, making $F$ concave along every nonnegative direction and convex along every coordinate-pair exchange direction, and all first partial derivatives are nonnegative.

Let $E$ be a finite set and let $f : 2^E \to \mathbb{R}_{\ge 0}$ be monotone submodular with multilinear extension $F : [0, 1]^E \to \mathbb{R}$. Then for every $x \in [0, 1]^E$:

1. (**Diagonal linearity**) For every $i \in E$, $\frac{\partial^2 F}{\partial x_i^2}(x) = 0$.
2. (**Nonpositive cross partials**) For all distinct $i, j \in E$,

$$
\frac{\partial^2 F}{\partial x_i \partial x_j}(x) = \mathbb{E}_{R \sim x}\bigl[ f(R_{ij}) - f(R_i) - f(R_j) + f(R_0) \bigr] \le 0,
$$

where $R_0 = R \setminus \{i, j\}$, $R_i = R_0 \cup \{i\}$, $R_j = R_0 \cup \{j\}$, and $R_{ij} = R_0 \cup \{i, j\}$.

3. (**Directional concavity and exchange convexity**) For every nonnegative direction $d \in \mathbb{R}_{\ge 0}^E$, the univariate restriction $t \mapsto F(x + t d)$ is concave on $\{ t : x + t d \in [0, 1]^E \}$. For every pair of distinct elements $i, j \in E$, the exchange restriction $t \mapsto F(x + t(\chi^{\{i\}} - \chi^{\{j\}}))$ is convex on $\{ t : x + t(\chi^{\{i\}} - \chi^{\{j\}}) \in [0, 1]^E \}$.
4. (**Monotonicity**) $\frac{\partial F}{\partial x_i}(x) \ge 0$ for every $i \in E$.

## Proof idea

Multilinearity directly yields (1), and differentiating $F(x) = \mathbb{E}_{R \sim x}[f(R)]$ with respect to $x_i$ and $x_j$ ($i \ne j$) gives the displayed expectation in (2), whose integrand is $\le 0$ pointwise by submodularity of $f$. For any direction $d$, the second directional derivative is

$$
d^\top \nabla^2 F(x) d = \sum_{i \ne j} d_i d_j \frac{\partial^2 F}{\partial x_i \partial x_j}(x),
$$

which is $\le 0$ whenever $d \ge 0$ and equals $-2 \frac{\partial^2 F}{\partial x_i \partial x_j}(x) \ge 0$ when $d = \chi^{\{i\}} - \chi^{\{j\}}$, giving (3). Part (4) follows directly from $f(R \cup \{i\}) - f(R \setminus \{i\}) \ge 0$ for monotone $f$.

## Depends on

- [Multilinear extension of a submodular function](multilinear-extension-of-submodular-function.md)

## Proof depends on

- [Diminishing marginal returns characterize submodularity](../../../ComputerScience/algorithm-design-and-optimization/greedy-algorithms-and-matroids/submodular-maximization-and-oracle-complexity/diminishing-marginal-returns.md)
- [Multilinear extension of a submodular function](multilinear-extension-of-submodular-function.md)

## Sources

- G. Calinescu, C. Chekuri, M. Pál, and J. Vondrák, "Maximizing a monotone submodular function subject to a matroid constraint", *SIAM Journal on Computing* 40(6) (2011), 1740–1766 (§3.1), <https://doi.org/10.1137/080733991>
