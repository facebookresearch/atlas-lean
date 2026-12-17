# Ji–Telgarsky decomposition of gradient descent on nonseparable data

For any finite binary dataset under logistic loss, $\mathbb{R}^d$ splits orthogonally into a strictly overlapping subspace where gradient descent converges to a finite minimizer and a separable complement where, when some example lies outside the overlapping index set ($S_c \ne \{1, \dots, n\}$), it diverges along the max-margin ray.

Let $S = \{(x_i, y_i)\}_{i=1}^n \subset \mathbb{R}^d \times \{-1, +1\}$ be any finite dataset (not necessarily separable) normalized so that $\|y_i x_i\|_2 \le 1$ for all $i$, let $\ell(z) = \log(1 + e^{-z})$ be the logistic loss, and let

$$
\mathcal{L}(w) = \frac{1}{n} \sum_{i=1}^{n} \ell(y_i \langle w, x_i \rangle).
$$

Define the **strongly convex (overlapping) index set** $S_c \subseteq \{1, \dots, n\}$ as the largest subset on which no $w$ satisfies $y_i \langle w, x_i \rangle \ge 0$ for all $i \in S_c$ with strict inequality on some $i \in S_c$, let $L_c = \operatorname{span}\{x_i : i \in S_c\}$, and let $\Pi_c$ and $\Pi_\perp$ denote orthogonal projections onto $L_c$ and $L_c^\perp$.

1. **Finite minimizer on $L_c$ (part of Theorem 2).** The restricted empirical risk $\mathcal{L}_{S_c}$ summed over $i \in S_c$ is strongly convex on every compact subset of $L_c$ and attains a unique minimizer $\bar{w} \in L_c$.
2. **Separability on $L_c^\perp$ (part of Theorem 2).** The projected complement $\{(\Pi_\perp x_i, y_i) : i \notin S_c\}$ is completely linearly separable in $L_c^\perp$ (when $S_c \ne \{1, \dots, n\}$), with unique unit $\ell_2$ max-margin direction $\hat{u} \in L_c^\perp$.
3. **Iterate asymptotics (implied by Theorem 7).** Along gradient descent $w_{t+1} = w_t - \eta_t \nabla \mathcal{L}(w_t)$ initialized at $w_0 = 0$ with step-size schedule $\eta_t = 1 / \sqrt{t + 1}$ (or constant $\eta = 1$ in the completely separable case $S_c = \emptyset$),

    $$
    \lim_{t \to \infty} \Pi_c w_t = \bar{w},
    $$

    and whenever $S_c \ne \{1, \dots, n\}$, $\|\Pi_\perp w_t\|_2 \to +\infty$ and $\Pi_\perp w_t / \|\Pi_\perp w_t\|_2 \to \hat{u}$ as $t \to \infty$.

## Depends on

- [Separability, quasi-separation, and strict overlap for binary data](linear-separability-and-strict-overlap.md)
- [Albert–Anderson criterion for finite logistic-loss minimizers](logistic-loss-finite-minimizer-iff-overlap.md)

## Proof depends on

- [Separability, quasi-separation, and strict overlap for binary data](linear-separability-and-strict-overlap.md)
- [Albert–Anderson criterion for finite logistic-loss minimizers](logistic-loss-finite-minimizer-iff-overlap.md)
- [Implicit bias of GD on separable logistic regression](../implicit-bias-of-gd-on-separable-logistic-regression.md)
- [Sublinear rate of gradient descent for smooth convex functions](../../../../../Analysis/convex-analysis-and-variations/convex-optimization-algorithms/gradient-descent/gradient-descent-convex-sublinear-rate.md)

## Sources

- Z. Ji and M. Telgarsky, *The implicit bias of gradient descent on nonseparable data*, Proceedings of the 32nd Conference on Learning Theory (COLT 2019), PMLR 99, 1772–1798, Theorems 2 and 7. <https://proceedings.mlr.press/v99/ji19a.html>
