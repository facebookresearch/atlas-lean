# Curse of dimensionality for lp randomized smoothing when p > 2

For any $p > 2$ (including $\ell_\infty$), randomized smoothing with i.i.d. coordinate noise of fixed per-coordinate variance cannot certify a dimension-independent $\ell_p$ radius uniformly over all measurable classifiers at a fixed top probability $p_A \in (1/2, 1)$, under the noise assumptions below: the supremum of certifiable radii decays as $O(d^{1/p - 1/2})$.

Let $d \ge 1$ and $p \in (2, \infty]$, and consider randomized smoothing of measurable base classifiers $f : \mathbb{R}^d \to Y$ using a noise vector $Z = (Z_1, \dots, Z_d)$ with i.i.d. coordinates (each coordinate symmetric with zero mean, variance $\sigma^2$ and a continuous density, with $\sigma > 0$ fixed as $d$ grows).

Under the concentration hypotheses of Kumar, Levine, Goldstein, and Feizi (ICML 2020, Theorems 1–2):

1. **Dimension-dependent $\ell_p$ radius ceiling.** For a fixed smoothed top-class probability $p_A \in (1/2, 1)$ and fixed per-coordinate noise variance $\sigma^2 > 0$, the supremum $r_p(d)$ of the $\ell_p$ radii that can be certified for all base classifiers with top probability $p_A$ satisfies

$$
r_p(d) = O\bigl(d^{1/p - 1/2}\bigr) \qquad (\text{and } r_\infty(d) = O(d^{-1/2}) \text{ for } p = \infty)
$$

as $d \to \infty$.


2. **Sharp transition at $p = 2$.** The exponent $1/p - 1/2$ is strictly negative if and only if $p > 2$, contrasting with dimension-free $\ell_2$ certification at $p = 2$ (where, for Gaussian smoothing, $R = \sigma \Phi^{-1}(p_A)$ is independent of $d$).

## Expansion

- Fix a finite class set $\mathcal C$ with at least two labels and a deterministic rule for breaking ties. For each measurable $h\colon\mathbb R^d\to\mathcal C$ and $\Delta\sim\mathcal P$, set $p_c(x)=\mathbb P(h(x+\Delta)=c)$ and let $\bar h(x)$ maximize this probability using the fixed rule. Write $p_1(x)\ge p_2(x)$ for the two largest probabilities. For realizable values $p_1\ge p_2$ in $(0,1)$, define $r_p^*$ as the supremum of the radii $r\ge0$ for which $\bar h(x+\delta)=\bar h(x)$ for every $\|\delta\|_p\le r$ and every such classifier attaining these two values at $x$. A supremum need not itself be safe (Kumar, Levine, Goldstein and Feizi, 2020, arXiv:2002.03239v2, Section 2).
- Prove that if some classifier $h$ with $p_1(x)=p_1$ and $p_2(x)=p_2$ and some point $x'$ satisfy $\bar h(x')\ne\bar h(x)$, then $r_p^*\le\|x'-x\|_p$ (stated without proof in Kumar, Levine, Goldstein and Feizi, 2020, arXiv:2002.03239v2, Section 2).
- Prove that if the coordinates $Z_1,\dots,Z_d$ of $\Delta$ are independent and identically distributed, symmetric, with mean $0$, variance $\sigma^2$ and a continuous density, then $S=\sum_{i=1}^dZ_i$ is symmetric with mean $0$, variance $d\sigma^2$ and an atomless distribution (stated without proof in Kumar, Levine, Goldstein and Feizi, 2020, arXiv:2002.03239v2, proof of Theorem 1).
- Assume $S$ is atomless with strictly increasing distribution function, $x=0$ and $p_1=p_1(0)>1/2$. Choose $0<s_1\le s_2$ with $\mathbb P(S\le s_1)=p_1$ and $\mathbb P(S>s_2)=p_2=p_2(0)$. Construct a measurable classifier $g$ attaining both masses: assign class one when $\sum_i w_i\le s_1$ and class two when $\sum_i w_i>s_2$. Partition the intervening slab measurably among the remaining labels, with mass at most $p_2$ per label; realizability and atomlessness allow this. In the binary case $s_1=s_2$ and the second region is the strict complement of the first. Prove that for $x'=\varepsilon\mathbf 1$ with $\varepsilon\ge0$, equality $\bar g(x')=\bar g(0)$ requires $\varepsilon d\le(s_1+s_2)/2$ (Kumar, Levine, Goldstein and Feizi, 2020, arXiv:2002.03239v2, proof of Theorem 1).
- For this witness attaining both prescribed probabilities, prove that if $\bar g(\varepsilon\mathbf 1)=\bar g(0)$ only when $\varepsilon d\le(s_1+s_2)/2$, then $r_p^*\le(s_1+s_2)/(2d^{1-1/p})$ (Kumar, Levine, Goldstein and Feizi, 2020, arXiv:2002.03239v2, proof of Theorem 1).
- Prove that $\mathbb P(S\ge s)=\mathbb P(|S|\ge s)/2\le d\sigma^2/(2s^2)$ for $s>0$ (Kumar, Levine, Goldstein and Feizi, 2020, arXiv:2002.03239v2, proof of Theorem 1).
- Prove that $s_2\le\sqrt d\,\sigma/\sqrt{2p_2(x)}$ (Kumar, Levine, Goldstein and Feizi, 2020, arXiv:2002.03239v2, proof of Theorem 1).
- Prove that $s_1\le\sqrt d\,\sigma/\sqrt{2(1-p_1(x))}$ (Kumar, Levine, Goldstein and Feizi, 2020, arXiv:2002.03239v2, proof of Theorem 1).

A complete expansion decomposes this impossibility result into explicit formal leaves:

1. **Norm-ratio concentration for i.i.d. noise.** Prove that for fixed $2<p<\infty$ and i.i.d. coordinates with a fixed nondegenerate symmetric generalized-Gaussian law, writing $Z \in \mathbb{R}^d$ for the noise vector, $\|Z\|_2 / \|Z\|_p$ concentrates around $\Theta(d^{1/2 - 1/p})$.
3. **General i.i.d. noise extension.** Extend the upper bound from Gaussian smoothing to arbitrary i.i.d. coordinate smoothing densities via total-variation / Pinsker or Rényi divergence bounds.

## Depends on

- [Neyman–Pearson halfspace optimality and tightness of the randomized-smoothing L2 radius](shifted-gaussian-neyman-pearson-halfspace-extremizer.md)

## Proof depends on

- [Neyman–Pearson halfspace optimality and tightness of the randomized-smoothing L2 radius](shifted-gaussian-neyman-pearson-halfspace-extremizer.md)

## Sources

- A. Kumar, A. Levine, T. Goldstein, and S. Feizi, *Curse of dimensionality on randomized smoothing for certifiable robustness*, Proceedings of the 37th International Conference on Machine Learning (ICML 2020), PMLR 119, 5458–5467, Theorems 1–2. <https://proceedings.mlr.press/v119/kumar20b.html>
- arXiv:2002.03239v2 (2020), read; published as A. Kumar, A. Levine, T. Goldstein and S. Feizi, *Proceedings of the 37th International Conference on Machine Learning* (ICML 2020), PMLR 119, 5458–5467.
