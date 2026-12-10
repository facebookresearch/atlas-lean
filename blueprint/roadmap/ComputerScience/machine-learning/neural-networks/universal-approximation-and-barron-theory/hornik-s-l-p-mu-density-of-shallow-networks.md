# Hornik's $L^p(\mu)$ density of shallow networks

This page asks whether finite single-hidden-layer feedforward networks with a bounded, measurable activation function can approximate every function in $L^p(\mu)$, for a finite Borel measure $\mu$ on $\mathbb{R}^k$, in the $L^p(\mu)$ norm.

Let $k \ge 1$ be an integer, let $1 \le p < \infty$, and let $\mu$ be any finite nonnegative Borel measure on $\mathbb{R}^k$ (no compact-support assumption is required). The exponent $p = \infty$ is excluded. Here $L^p(\mu)$ is the space of Borel measurable functions $f : \mathbb{R}^k \to \mathbb{R}$ with $\int_{\mathbb{R}^k} |f(x)|^p \, d\mu(x) < \infty$. Let $\psi : \mathbb{R} \to \mathbb{R}$ be Borel measurable and bounded, and not Lebesgue-almost-everywhere equal to a constant.

Let $\Sigma(\psi)$ denote the vector space of finite single-hidden-layer feedforward networks

$$
g(x) = \sum_{j=1}^{N} \beta_j \psi(a_j^\top x + \theta_j),
$$

where $N \ge 1$, $\beta_j, \theta_j \in \mathbb{R}$, $a_j \in \mathbb{R}^k$, and $a_j^\top x$ is the inner product of $a_j$ and $x \in \mathbb{R}^k$.

**Theorem.** Then $\Sigma(\psi)$ is dense in $L^p(\mu)$: for every $f \in L^p(\mu)$ and every $\varepsilon > 0$, there exists $g \in \Sigma(\psi)$ such that
$$
\left( \int_{\mathbb{R}^k} |f(x) - g(x)|^p \, d\mu(x) \right)^{1/p} < \varepsilon.
$$

## Depends on

None.

## Proof depends on

- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md)

## Sources

- K. Hornik, *Approximation capabilities of multilayer feedforward networks*, Neural Networks 4(2) (1991), 251–257, Theorem 1. <https://doi.org/10.1016/0893-6080(91)90009-T>
