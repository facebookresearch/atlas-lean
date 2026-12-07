# Curse of dimensionality for lp randomized smoothing when p > 2

For any $p > 2$ (including $\ell_\infty$), randomized smoothing with i.i.d. coordinate noise cannot certify a dimension-independent $\ell_p$ radius at fixed noise norm and class probability: the maximum certifiable radius decays as $O(d^{1/p - 1/2})$.

Let $d \ge 1$ and $p \in (2, \infty]$, and consider randomized smoothing of measurable base classifiers $f : \mathbb{R}^d \to Y$ using a noise vector $Z = (Z_1, \dots, Z_d)$ with i.i.d. coordinates (for example, a generalized Gaussian distribution with exponent $\beta \ge 1$ and fixed per-coordinate scale $\sigma > 0$, or fixed expected $\ell_2$ noise norm $\mathbb{E}[\|Z\|_2^2] = \sigma_0^2$).

Under the concentration hypotheses of Kumar, Levine, Goldstein, and Feizi (ICML 2020, Theorems 1–2):

1. **Dimension-dependent $\ell_p$ radius ceiling.** For a fixed smoothed top-class probability $p_A \in (1/2, 1)$ and fixed $\ell_2$ noise magnitude $\sigma_0 > 0$, the largest $\ell_p$ radius $r_p(d)$ that can be certified for all base classifiers with top probability $p_A$ satisfies

$$
r_p(d) = O\bigl(d^{1/p - 1/2}\bigr) \qquad (\text{and } r_\infty(d) = O(d^{-1/2}) \text{ for } p = \infty)
$$

as $d \to \infty$.


2. **Sharp transition at $p = 2$.** The exponent $1/p - 1/2$ is strictly negative if and only if $p > 2$, contrasting with dimension-free $\ell_2$ certification at $p = 2$ (where $R = \sigma \Phi^{-1}(p_A)$ is independent of $d$).

## Expansion

A complete expansion decomposes this impossibility result into explicit formal leaves:

1. **Norm-ratio concentration for i.i.d. noise.** Prove that for i.i.d. symmetric generalized-Gaussian noise $Z \in \mathbb{R}^d$, $\|Z\|_2 / \|Z\|_p$ concentrates around $\Theta(d^{1/2 - 1/p})$.
2. **Linear halfspace adversary aligned with $\mathbf{1} \in \mathbb{R}^d$.** Show that a single perturbation $\delta = r_p d^{-1/p} \mathbf{1}$ (which has $\|\delta\|_p = r_p$ and $\|\delta\|_2 = r_p d^{1/2 - 1/p}$) flips the smoothed halfspace classifier whenever $r_p > C d^{1/p - 1/2}$.
3. **General i.i.d. noise extension.** Extend the upper bound from Gaussian smoothing to arbitrary i.i.d. coordinate smoothing densities via total-variation / Pinsker or Rényi divergence bounds.

## Depends on

- [Neyman–Pearson halfspace optimality and tightness of the randomized-smoothing L2 radius](shifted-gaussian-neyman-pearson-halfspace-extremizer.md)

## Proof depends on

- [Neyman–Pearson halfspace optimality and tightness of the randomized-smoothing L2 radius](shifted-gaussian-neyman-pearson-halfspace-extremizer.md)

## Sources

- A. Kumar, A. Levine, T. Goldstein, and S. Feizi, *Curse of dimensionality on randomized smoothing for certifiable robustness*, Proceedings of the 37th International Conference on Machine Learning (ICML 2020), PMLR 119, 5458–5467, Theorems 1–2. <https://proceedings.mlr.press/v119/kumar20b.html>
