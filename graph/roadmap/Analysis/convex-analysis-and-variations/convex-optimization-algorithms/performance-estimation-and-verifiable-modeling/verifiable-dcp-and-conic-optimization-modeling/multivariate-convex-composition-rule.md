# Multivariate extended-value convex composition rule

If $h \colon \mathbb{R}^k \to \mathbb{R} \cup \{+\infty\}$ is convex and each coordinate function $g_i \colon \mathbb{R}^n \to \mathbb{R} \cup \{-\infty, +\infty\}$ matches the extended monotonicity of $h$ in argument $i$ (convex for nondecreasing, concave for nonincreasing, or affine for arbitrary), then the composition $x \mapsto h(g_1(x), \dots, g_k(x))$ is convex on $\mathbb{R}^n$.

Let $h \colon \mathbb{R}^k \to \mathbb{R} \cup \{+\infty\}$ be convex (with extended value $+\infty$ outside $\operatorname{dom} h \subseteq \mathbb{R}^k$), and let $g_1, \dots, g_k \colon \mathbb{R}^n \to \mathbb{R} \cup \{-\infty, +\infty\}$. Assume that for every $i \in \{1, \dots, k\}$, at least one of the following three conditions holds:

1. $h$ is nondecreasing in argument $i$ (extended to $\mathbb{R} \cup \{+\infty\}$ by setting $h(\dots, +\infty, \dots) = +\infty$) and $g_i \colon \mathbb{R}^n \to \mathbb{R} \cup \{+\infty\}$ is convex;
2. $h$ is nonincreasing in argument $i$ (extended to $\mathbb{R} \cup \{-\infty\}$ by setting $h(\dots, -\infty, \dots) = +\infty$) and $g_i \colon \mathbb{R}^n \to \mathbb{R} \cup \{-\infty\}$ is concave;
3. $g_i \colon \mathbb{R}^n \to \mathbb{R}$ is affine (no monotonicity condition on $h$ in coordinate $i$).

Then the composite function $f(x) := \tilde{h}(g_1(x), \dots, g_k(x))$ is convex on $\mathbb{R}^n$, where $\tilde{h}$ denotes the extended-value extension of $h$ taking value $+\infty$ outside $\operatorname{dom} h$. Symmetrically, replacing $h$ by a concave function extended by $-\infty$ outside $\operatorname{dom} h$ and flipping the required curvature of each argument $g_i$ (concave when $\tilde{h}$ is nondecreasing in argument $i$, convex when $\tilde{h}$ is nonincreasing in argument $i$, or affine) gives concavity of $f$.

Proof: let $x, y \in \operatorname{dom} f$ and $\theta \in [0, 1]$, and put $z := \theta x + (1 - \theta) y$. For each $i$, define $u_i := \theta g_i(x) + (1 - \theta) g_i(y)$. In case (1), $g_i(z) \le u_i$; in case (2), $g_i(z) \ge u_i$; in case (3), $g_i(z) = u_i$. Applying extended coordinatewise monotonicity of $\tilde{h}$ one coordinate at a time (at $i = 1, \dots, k$) gives $\tilde{h}(g_1(z), \dots, g_k(z)) \le \tilde{h}(u_1, \dots, u_k)$, and convexity of $\tilde{h}$ gives

$$
\tilde{h}(u_1, \dots, u_k) \le \theta \tilde{h}(g_1(x), \dots, g_k(x)) + (1 - \theta) \tilde{h}(g_1(y), \dots, g_k(y)) = \theta f(x) + (1 - \theta) f(y).
$$

Note the essential role of **extended** monotonicity of $\tilde{h}$: for instance, $h(t) = t^{3/2}$ on $[0, \infty)$ is convex and nondecreasing on its domain $[0, \infty)$, yet its extended-value extension $\tilde{h}(t) = +\infty$ for $t < 0$ is *not* nondecreasing on $\mathbb{R}$ (since $\tilde{h}(-1) = +\infty > 0 = \tilde{h}(0)$), so composing it with a convex $g$ requires ensuring $g(x) \ge 0$ (whereas setting $\tilde{h}(t) = 0$ for $t < 0$ produces the extended-nondecreasing convex atom $\max(t, 0)^{3/2}$).

## Depends on

- [Disciplined Convex Programming curvature, sign, and monotonicity attributes](dcp-curvature-sign-and-monotonicity-algebra.md)
- [Finite sums of convex functions are convex](../../../convex-functions-and-duality/convex-on-finset-sum.md)

## Proof depends on

- [Disciplined Convex Programming curvature, sign, and monotonicity attributes](dcp-curvature-sign-and-monotonicity-algebra.md)

## Sources

- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, Section 3.2.4 (Composition, eq. (3.11)), [book site](https://web.stanford.edu/~boyd/cvxbook/).
- M. Grant, S. Boyd, and Y. Ye, "Disciplined convex programming," in *Global Optimization: From Theory to Implementation*, Springer, 2006, Section 3.1, [doi:10.1007/0-387-30528-9_7](https://doi.org/10.1007/0-387-30528-9_7).
