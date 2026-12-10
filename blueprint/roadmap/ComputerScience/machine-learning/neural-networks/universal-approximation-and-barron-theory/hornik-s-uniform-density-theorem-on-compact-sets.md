# Hornik's uniform density theorem on compact sets

This page asks whether finite single-hidden-layer feedforward networks with a continuous, bounded activation function can approximate every continuous function on a compact subset of $\mathbb{R}^k$ uniformly, that is, in the supremum norm.

Let $k \ge 1$ be an integer, and let $\psi : \mathbb{R} \to \mathbb{R}$ be Borel measurable. Let $\Sigma(\psi)$ denote the vector space of finite single-hidden-layer feedforward networks

$$
g(x) = \sum_{j=1}^{N} \beta_j \psi(a_j^\top x + \theta_j),
$$

where $N \ge 1$, $\beta_j, \theta_j \in \mathbb{R}$, $a_j \in \mathbb{R}^k$, and $a_j^\top x$ is the inner product of $a_j$ and $x \in \mathbb{R}^k$.

For a compact subset $K \subset \mathbb{R}^k$, $C(K)$ is the space of continuous functions $f : K \to \mathbb{R}$ with the supremum norm $\sup_{x \in K} |f(x)|$. A set of functions on $\mathbb{R}^k$ is uniformly dense in $C(K)$ when, for every $f \in C(K)$ and every $\varepsilon > 0$, some $g$ in the set satisfies $\sup_{x \in K} |f(x) - g(x)| < \varepsilon$.

**Theorem.** If in addition $\psi$ is continuous, bounded, and nonconstant, then $\Sigma(\psi)$ is uniformly dense in $C(K)$ for every compact subset $K \subset \mathbb{R}^k$.

## Depends on

- [Hornik's $L^p(\mu)$ density of shallow networks](hornik-s-l-p-mu-density-of-shallow-networks.md)

## Proof depends on

- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md)

## Background

- [Universal approximation theorem](../../../../Analysis/approximation-theory/universal-approximation.md): uniform approximation for continuous non-polynomial activations

## Sources

- K. Hornik, *Approximation capabilities of multilayer feedforward networks*, Neural Networks 4(2) (1991), 251–257, Theorem 2. <https://doi.org/10.1016/0893-6080(91)90009-T>
