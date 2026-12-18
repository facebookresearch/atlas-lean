# Von Neumann multisector growth model

In the von Neumann multisector growth model with $m$ goods, a *technology* is a closed convex cone $T \subseteq \mathbb{R}^m_+ \times \mathbb{R}^m_+$ of input–output pairs $(x, y)$ such that $(0, y) \in T$ implies $y = 0$. A *program* of length $N$ from initial stocks $x_0 \in \mathbb{R}^m_+$ is a sequence $x_0, x_1, \dots, x_N$ with $(x_{t-1}, x_t) \in T$ for every $t = 1, \dots, N$.

A *von Neumann ray* is a triple $(\bar x, \lambda, \bar p)$ of stocks $\bar x \in \mathbb{R}^m_+$ with $\bar x \ne 0$, a growth factor $\lambda > 0$ with $(\bar x, \lambda \bar x) \in T$, and a price vector $\bar p \in \mathbb{R}^m_+$ such that

$$
\bar p \cdot y \le \lambda \, \bar p \cdot x \quad \text{for every } (x, y) \in T, \qquad \bar p \cdot \bar x > 0 .
$$

The ray is *strict* if the inequality $\bar p \cdot y \le \lambda \, \bar p \cdot x$ is strict for every $(x, y) \in T$ that is not a nonnegative multiple of $(\bar x, \lambda \bar x)$. For nonzero vectors $x$, the *angular distance* to the ray is

$$
d(x, \bar x) = \left\lVert \frac{x}{\lVert x \rVert} - \frac{\bar x}{\lVert \bar x \rVert} \right\rVert .
$$

## Sources

- Roy Radner, "Paths of Economic Growth that are Optimal with Regard only to Final States: A Turnpike Theorem", *The Review of Economic Studies* 28(2):98–104, 1961, [doi:10.2307/2295707](https://doi.org/10.2307/2295707).
