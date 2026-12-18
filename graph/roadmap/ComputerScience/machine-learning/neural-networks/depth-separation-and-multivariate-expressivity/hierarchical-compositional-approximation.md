# Compositional approximation without the curse of dimensionality

Deep networks whose architecture matches a binary-tree composition of smooth bivariate functions on $[-1,1]^n$ achieve uniform error $\varepsilon$ with $O((n-1)\varepsilon^{-2/m})$ units, avoiding the shallow $O(\varepsilon^{-n/m})$ rate.

Let $n = 2^k$ ($k \ge 1$) and let $m \ge 1$ be an integer. A function $f : [-1, 1]^n \to \mathbb{R}$ is a **binary-tree compositional function** of local smoothness $m$ if it is formed by a balanced binary tree of $n - 1$ internal nodes, where each node computes a bivariate function $h_v : [-1, 1]^2 \to [-1, 1]$ in the class $W^2_m$ of Poggio et al.: for $q$ variables, $W^q_m$ consists of the functions with **continuous** partial derivatives of all orders up to $m$ such that $\|h\|_\infty + \sum_{1 \le |k|_1 \le m} \|D^k h\|_\infty \le 1$.

Let $\sigma : \mathbb{R} \to \mathbb{R}$ be an infinitely differentiable non-polynomial activation function. Then for every $\varepsilon \in (0, 1)$, there exists a deep compositional network matching the binary-tree topology with total number of hidden units

$$
N = O\bigl((n - 1)\, \varepsilon^{-2/m}\bigr)
$$

(with implied constant depending on $m$ and the tree Lipschitz factors) that approximates $f$ to uniform error at most $\varepsilon$ on $[-1, 1]^n$. By contrast, under continuous parameter selection, approximating the class $W^n_m$ on $[-1, 1]^n$ by a shallow network requires $\Theta(\varepsilon^{-n/m})$ units by nonlinear $n$-width lower bounds.

## Depends on

- [Universal approximation theorem](../../../../Analysis/approximation-theory/universal-approximation.md)

## Proof depends on

- [Universal approximation theorem](../../../../Analysis/approximation-theory/universal-approximation.md)
- [Yarotsky's deep ReLU approximation of Sobolev functions](../universal-approximation-and-barron-theory/fixed-architecture-relu-bound-for-sobolev-functions.md)

## Expansion

A complete expansion formalizes three components:

1. **Bivariate smooth-network approximation (Mhaskar 1996).** Show that any $h \in W^2_m$ is approximated to uniform error $\delta$ by a single-hidden-layer network with smooth non-polynomial activation and $O(\delta^{-2/m})$ units.
2. **Lipschitz error propagation through a fixed binary tree.** For fixed $n = 2^k$ and bounded node Lipschitz constants, bound the cumulative uniform output error when each of the $n - 1$ bivariate nodes is approximated to accuracy $\delta$.
3. **Unit count.** Choose $\delta$ proportional to $\varepsilon$ (absorbing the tree propagation factor for fixed $n, m$) and sum the $O(\delta^{-2/m})$ units across all $n - 1$ nodes.

## Sources

- T. Poggio, H. Mhaskar, L. Rosasco, B. Miranda, and Q. Liao, *Why and when can deep-but not shallow-networks avoid the curse of dimensionality: a review*, International Journal of Automation and Computing 14(5) (2017), 503–519, Theorems 1 and 2. <https://doi.org/10.1007/s11633-017-1054-2>
