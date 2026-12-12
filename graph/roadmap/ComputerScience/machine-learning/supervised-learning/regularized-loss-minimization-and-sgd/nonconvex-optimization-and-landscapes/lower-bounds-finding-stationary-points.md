# Lower bounds for finding stationary points of smooth functions

Carmon, Duchi, Hinder and Sidford proved that deterministic and randomized first-order methods need order Delta L over epsilon squared gradient queries in the worst case to find an epsilon-stationary point of a smooth nonconvex function.

**Theorem (Carmon–Duchi–Hinder–Sidford, 2020).** For $\Delta, L > 0$ let $\mathcal{F}(\Delta, L)$ be the class of twice differentiable $F : \mathbb{R}^d \to \mathbb{R}$, over all dimensions $d$, with $L$-Lipschitz gradient and $F(0) - \inf F \le \Delta$. A first-order algorithm queries points $x^{(1)}, x^{(2)}, \ldots$, each a measurable function of previous answers $(F(x^{(i)}), \nabla F(x^{(i)}))$ and of independent randomness, and after $T$ queries we count the first query at which $\|\nabla F(x^{(t)})\| \le \varepsilon$. There is an absolute constant $c > 0$ such that for all $0 < \varepsilon \le \sqrt{L\Delta}$: for every deterministic first-order algorithm there is $F \in \mathcal{F}(\Delta, L)$ (in dimension $d = 1 + \lceil c'\Delta L/\varepsilon^2\rceil$) on which none of the first $c\,\Delta L\varepsilon^{-2}$ queries is $\varepsilon$-stationary; and for every randomized first-order algorithm there is $F \in \mathcal{F}(\Delta, L)$, in dimension polynomial in $\Delta L/\varepsilon^2$, on which with probability at least $1/2$ none of the first $c\,\Delta L\varepsilon^{-2}$ queries is $\varepsilon$-stationary. These bounds match gradient descent up to constants.

## Expansion

The hard instance is the zero-chain function $\bar F_T$ built from smooth bump functions $\Psi, \Phi$: its gradient norm is at least $1$ at every point $x$ with $x_T = 0$, and any zero-respecting algorithm reveals at most one new nonzero coordinate per query. Scaling $F(x) = \frac{L\lambda^2}{\ell_1}\bar F_T(x/\lambda)$ with $\lambda \propto \varepsilon/L$ and $T \propto \Delta L/\varepsilon^2$ places $F$ in $\mathcal{F}(\Delta, L)$ and turns gradient norm $1$ into $\varepsilon$. Deterministic algorithms are handled by adversarially rotating the chain so that every query is zero-respecting; randomized algorithms by a random orthogonal embedding of $\bar F_T$ into a much higher dimension, where with high probability each query has small correlation with undiscovered directions, which also covers arbitrary query and output points.

Key unstated prerequisites needed before this node is ready for formalization:

- The zero-chain function $\bar F_T$ and its large-gradient property.
- Zero-respecting algorithms and the one-coordinate-per-query discovery bound.
- Random orthogonal embeddings for randomized algorithms.

## Depends on

- [Nonconvex SGD stationarity rate for smooth objectives](nonconvex-sgd-stationarity-rate.md)

## Proof depends on

- [Nonconvex SGD stationarity rate for smooth objectives](nonconvex-sgd-stationarity-rate.md)

## Sources

- Y. Carmon, J. C. Duchi, O. Hinder and A. Sidford, "Lower bounds for finding stationary points I", Mathematical Programming 184(1–2) (2020), 71–120, [doi:10.1007/s10107-019-01406-y](https://doi.org/10.1007/s10107-019-01406-y) (main lower bounds for deterministic and randomized first-order methods).
