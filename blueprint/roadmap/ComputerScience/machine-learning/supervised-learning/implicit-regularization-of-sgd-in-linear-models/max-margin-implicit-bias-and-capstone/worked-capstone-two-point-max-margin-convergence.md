# Exact max-margin convergence in the two-point logistic capstone

For $x_1 = (1,1), y_1 = +1$ and $x_2 = (1,-1), y_2 = -1$, the unique $\ell_2$ max-margin separator is $(0,1)$ with margin $1$, and logistic gradient flow from $(0,0)$ satisfies $w(t)/\|w(t)\|_2 = (0,1)$ for all $t > 0$.

Let $S$ be the two-point dataset $\{((1, 1), +1), ((1, -1), -1)\}$ in $\mathbb{R}^2 \times \{\pm 1\}$.

1. **Exact $\ell_2$ hard-margin SVM separator and margin.** Every feasible vector $w = (w_1, w_2) \in \mathbb{R}^2$ satisfying the margin constraints $y_1 \langle w, x_1 \rangle = w_1 + w_2 \ge 1$ and $y_2 \langle w, x_2 \rangle = -w_1 + w_2 \ge 1$ obeys $2 w_2 = (w_1 + w_2) + (-w_1 + w_2) \ge 2$, hence $w_2 \ge 1$ and

    $$
    \|w\|_2^2 = w_1^2 + w_2^2 \ge 0 + 1^2 = 1,
    $$

    with equality if and only if $w_1 = 0$ and $w_2 = 1$. Therefore the unique hard-margin SVM solution is $\hat{w} = (0, 1)$, its unit direction is $\hat{w} / \|\hat{w}\|_2 = (0, 1)$, and the exact $\ell_2$ geometric margin is

    $$
    \gamma = \max_{\|u\|_2 = 1} \min_{i \in \{1, 2\}} y_i \langle u, x_i \rangle = \frac{1}{\|\hat{w}\|_2} = 1.
    $$

2. **Exact directional convergence of gradient flow.** For the logistic gradient flow $w(t) = (w_1(t), w_2(t))$ initialized at $w(0) = (0, 0)$, the symmetry lemma gives $w_1(t) = 0$ and $w_2(t) > 0$ for every $t > 0$ with $\|w(t)\|_2 = w_2(t) \to +\infty$, so

    $$
    \frac{w(t)}{\|w(t)\|_2} = (0, 1) = \frac{\hat{w}}{\|\hat{w}\|_2} \quad \text{for all } t > 0, \qquad \lim_{t \to +\infty} \frac{w(t)}{\|w(t)\|_2} = (0, 1).
    $$

    Note that $\mathcal{L}(0, w_2) = 2 \log(1 + e^{-w_2}) < \log 2$ once $w_2 > -\log(\sqrt{2} - 1)$, matching the threshold of Lyu and Li (Theorem 4.4, $L = 1$).

## Depends on

- [Hard-margin SVM and margin-based sample complexity](../../logistic-regression-and-support-vector-machines/hard-margin-svm-and-margin-based-sample-complexity.md)
- [Separability, quasi-separation, and strict overlap for binary data](linear-separability-and-strict-overlap.md)
- [Symmetry reduction and closed-form flow for the two-point logistic capstone](worked-capstone-two-point-logistic-symmetry.md)

## Proof depends on

- [Hard-margin SVM and margin-based sample complexity](../../logistic-regression-and-support-vector-machines/hard-margin-svm-and-margin-based-sample-complexity.md)
- [Separability, quasi-separation, and strict overlap for binary data](linear-separability-and-strict-overlap.md)
- [Symmetry reduction and closed-form flow for the two-point logistic capstone](worked-capstone-two-point-logistic-symmetry.md)
- [Logistic loss has no minimizer on separable data](../logistic-loss-has-no-minimizer-on-separable-data.md)

## Background

- [Implicit bias of GD on separable logistic regression](../implicit-bias-of-gd-on-separable-logistic-regression.md): discrete-time GD directional convergence theorem for separable data

## Sources

- K. Lyu and J. Li, *Gradient descent maximizes the margin of homogeneous neural networks*, Eighth International Conference on Learning Representations (ICLR 2020), Section 4.4, Theorem 4.4, Theorem A.8, and Remark A.2 ($L = 1$ logistic gradient-flow directional convergence and $\log 2$ threshold). <https://openreview.net/forum?id=SJeLIgBKPS>
- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society (2012), Chapters 1 and 2. <https://doi.org/10.1090/gsm/140>
