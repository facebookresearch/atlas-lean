# Information-theoretic lower bounds for stochastic convex optimization

Every method making T stochastic first-order oracle queries has minimax error at least of order L r sqrt(d/T) over convex Lipschitz functions on a cube, up to a cap, which cannot exceed the range 2 L r d^{1-1/p} of the class; analogous bounds hold under strong convexity.

**Theorem (oracle lower bounds for stochastic convex optimization).** For $p \in [1, \infty]$ let $q$ be its conjugate, $1/q = 1 - 1/p$. Let $S \subseteq \mathbb{R}^d$ be convex with $S \supseteq B_\infty(r) = \{ x : \|x\|_\infty \le r \}$, and let $\mathcal{F}_{\mathrm{cv}}(S, L, p)$ be the convex $f : S \to \mathbb{R}$ with $|f(x) - f(y)| \le L \|x - y\|_q$. A stochastic first-order oracle $\phi$ returns at a query $x$ a pair $(\hat f(x), \hat z(x))$ with $\mathbb{E}\hat f(x) = f(x)$, $\mathbb{E}\hat z(x) \in \partial f(x)$ and $\mathbb{E}\|\hat z(x)\|_p^2 \le L^2$; let $\mathcal{O}_{p,L}$ be the set of such oracles. For a method making $T$ adaptive queries and outputting $\hat x_T$, let $\varepsilon^*_T(\mathcal{F}, S; \phi)$ be the minimax value, over methods and $f \in \mathcal{F}$, of $\mathbb{E}[f(\hat x_T)] - \inf_S f$. There is a universal constant $c_0 > 0$ such that:

1. for $1 \le p \le 2$,

$$
\sup_{\phi \in \mathcal{O}_{p,L}} \varepsilon^*_T(\mathcal{F}_{\mathrm{cv}}, S; \phi) \ge \min\Bigl\{ c_0 \, L r \sqrt{\frac{d}{T}}, \ \frac{L r}{144} \Bigr\} ;
$$

2. for $p > 2$, the same holds with $c_0 L r d^{1 - 1/p} / \sqrt T$ and $L r d^{1 - 1/p} / 72$ in place of the two terms.

For $S = B_\infty(r)$, $p = 1$ and the subclass of functions that are in addition strongly convex with modulus $\gamma^2$ in the Euclidean norm (with $\gamma^2$ smaller, by a constant factor, than the largest modulus for which the class is nonempty), there are universal constants $c_1, c_2 > 0$ with

$$
\sup_{\phi} \varepsilon^*_T \ge \min\Bigl\{ c_1 \frac{L^2}{\gamma^2 T}, \ c_2 \, L r \sqrt{\frac{d}{T}}, \ \frac{L^2}{1152 \, \gamma^2 d}, \ \frac{L r}{144} \Bigr\} .
$$

On the cube every function in the class has range at most $2 L r d^{1 - 1/p}$, for every $p$, so no lower bound can exceed that. For $1 \le p \le 2$ the cap $L r / 144$ can be much smaller than this and is not explained by the range: at $p = 2$ the linear form with all coefficients $L / \sqrt d$ has range $2 L r \sqrt d$. It comes from the construction.

## Expansion

The proof reduces optimization to estimation: it builds a packing of functions indexed by vertices of the hypercube such that optimizing any of them to small error identifies the hidden vertex, and each oracle answer is a noisy coin flip whose bias encodes the vertex. Fano's inequality bounds the probability of identification by the mutual information between the vertex and the $T$ answers; the coin biases must stay in $[0, 1]$, which produces the cap terms. Pages needed: the coin-flipping oracle construction, the separation lemma linking optimization error to identification, the mutual-information bound for $T$ queries, and Fano's inequality.

## Depends on

- [The black-box first-order oracle model](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/lower-complexity-bounds-for-first-order-methods/black-box-first-order-oracle-model.md)

## Proof depends on

- [The black-box first-order oracle model](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/lower-complexity-bounds-for-first-order-methods/black-box-first-order-oracle-model.md)

## Sources

- A. Agarwal, P. L. Bartlett, P. Ravikumar and M. J. Wainwright, *Information-theoretic lower bounds on the oracle complexity of stochastic convex optimization*, IEEE Transactions on Information Theory 58(5), 3235-3249, 2012, Definitions 1-3 and Theorems 1 and 2, with numbering as in arXiv:1009.0571v3. <https://doi.org/10.1109/TIT.2011.2182178>
