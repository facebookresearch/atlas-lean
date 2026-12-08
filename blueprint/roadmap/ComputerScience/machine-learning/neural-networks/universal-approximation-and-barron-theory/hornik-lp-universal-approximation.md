# Hornik's $L^p$ universal approximation theorem

Single-hidden-layer feedforward networks with any bounded activation function that is not almost everywhere constant are dense in $L^p(\mu)$ for every $1 \le p < \infty$ and every finite Borel measure $\mu$ on $\mathbb{R}^k$.

Let $k \ge 1$ be an integer, let $1 \le p < \infty$, and let $\mu$ be any finite nonnegative Borel measure on $\mathbb{R}^k$ (no compact-support assumption is required). Let $\psi : \mathbb{R} \to \mathbb{R}$ be Borel measurable and bounded, and not Lebesgue-almost-everywhere equal to a constant.

Let $\Sigma(\psi)$ denote the vector space of finite single-hidden-layer feedforward networks

$$
g(x) = \sum_{j=1}^{N} \beta_j \psi(a_j^\top x + \theta_j),
$$

where $N \ge 1$, $\beta_j, \theta_j \in \mathbb{R}$, and $a_j \in \mathbb{R}^k$. Then $\Sigma(\psi)$ is dense in $L^p(\mu)$: for every $f \in L^p(\mu)$ and every $\varepsilon > 0$, there exists $g \in \Sigma(\psi)$ such that

$$
\left( \int_{\mathbb{R}^k} |f(x) - g(x)|^p \, d\mu(x) \right)^{1/p} < \varepsilon.
$$

If in addition $\psi$ is continuous, bounded, and nonconstant, then $\Sigma(\psi)$ is uniformly dense in $C(K)$ for every compact subset $K \subset \mathbb{R}^k$. The exponent $p = \infty$ is excluded from the $L^p(\mu)$ density statement.

## Depends on

None.

## Proof depends on

- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md)

## Background

- [Universal approximation theorem](../../../../Analysis/approximation-theory/universal-approximation.md): uniform approximation for continuous non-polynomial activations

## Sources

- K. Hornik, *Approximation capabilities of multilayer feedforward networks*, Neural Networks 4(2) (1991), 251–257, Theorems 1 and 2. <https://doi.org/10.1016/0893-6080(91)90009-T>
