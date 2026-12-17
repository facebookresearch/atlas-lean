# The Wong–Kolter backward value bounds the triangle optimum

In the triangle verification program, take $K=\{x\in\mathbb R^{n_0}:\|x-x_0\|_p\le\varepsilon\}$ with $x_0\in\mathbb R^{n_0}$, $\varepsilon\ge 0$, and $1\le p\le\infty$. Let $q$ satisfy $1/p+1/q=1$, with $1/\infty=0$. For every admissible choice of slopes in the Wong–Kolter backward recursion, let $(\nu_i)_{i=1}^L$ and $(\widehat\nu_i)_{i=0}^{L-1}$ be the resulting vectors. Define

$$
J=-\sum_{i=1}^{L} b_i^\top\nu_i-x_0^\top\widehat\nu_0-\varepsilon\|\widehat\nu_0\|_q+\sum_{i=1}^{L-1}\ \,\sum_{\substack{1\le j\le n_i\\\ell_{ij}<0<u_{ij}}}\ell_{ij}[\nu_{ij}]_+,
$$

where $[r]_+=\max(r,0)$. Then $J\le v_\triangle\le\min_{x\in K}c^\top f(x)$.

## Depends on

- [Triangle relaxation of a ReLU verification objective](relu-triangle-verification-program.md)
- [Wong–Kolter backward dual recursion](wong-kolter-backward-dual-recursion.md)

## Proof depends on

- [Triangle convex-hull relaxation of an unstable ReLU neuron](relu-triangle-convex-hull-relaxation.md)

## Sources

- E. Wong and J. Z. Kolter, Provable defenses against adversarial examples via the convex outer adversarial polytope, ICML 2018, PMLR 80, 5286–5295, proceedings version https://proceedings.mlr.press/v80/wong18a.html, Section 3.1, problem (4), and Section 3.2, Theorem 1, equations (5)–(8), and the paragraph on other input norms.
