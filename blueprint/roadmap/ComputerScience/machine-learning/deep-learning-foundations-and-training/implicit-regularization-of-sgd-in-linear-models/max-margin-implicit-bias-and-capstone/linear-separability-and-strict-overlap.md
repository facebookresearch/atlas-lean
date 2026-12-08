# Separability, quasi-separation, and strict overlap for binary data

Every finite binary dataset $\{(x_i, y_i)\}_{i=1}^n$ in $\mathbb{R}^d \times \{\pm 1\}$ falls into one of three geometric regimes: complete linear separability, quasi-complete separation, or strict overlap.

Let $d \ge 1$ and $n \ge 1$ be integers, and let $S = \{(x_i, y_i)\}_{i=1}^n$ with $x_i \in \mathbb{R}^d$ and $y_i \in \{-1, +1\}$. Set the signed feature vectors $z_i = y_i x_i \in \mathbb{R}^d$ and assume $\operatorname{span}\{x_1, \dots, x_n\} = \mathbb{R}^d$.

The dataset $S$ satisfies one of the following three mutually exclusive geometric configurations:

1. **Complete linear separability.** There exists $w \in \mathbb{R}^d$ such that

    $$
    \langle w, z_i \rangle = y_i \langle w, x_i \rangle > 0 \qquad \text{for all } i \in \{1, \dots, n\}.
    $$

2. **Quasi-complete separation.** $S$ is not completely linearly separable, yet there exists a nonzero $w \in \mathbb{R}^d \setminus \{0\}$ such that

    $$
    y_i \langle w, x_i \rangle \ge 0 \qquad \text{for all } i \in \{1, \dots, n\}.
    $$

3. **Strict overlap.** For every nonzero $w \in \mathbb{R}^d \setminus \{0\}$, there exists an index $i \in \{1, \dots, n\}$ with $y_i \langle w, x_i \rangle < 0$ (equivalently, $0 \in \operatorname{int}(\operatorname{conv}\{z_1, \dots, z_n\})$ under $\operatorname{span}\{x_i\} = \mathbb{R}^d$).

## Depends on

None.

## Proof depends on

None.

## Background

- [Hard-margin SVM and margin-based sample complexity](../../../supervised-learning/logistic-regression-and-support-vector-machines/hard-margin-svm-and-margin-based-sample-complexity.md): hard-margin SVM separator and maximum geometric margin on linearly separable data

## Sources

- A. Albert and J. A. Anderson, *On the existence of maximum likelihood estimates in logistic regression models*, Biometrika 71(1) (1984), 1–10, Section 2. <https://doi.org/10.1093/biomet/71.1.1>
- Z. Ji and M. Telgarsky, *The implicit bias of gradient descent on nonseparable data*, Proceedings of the 32nd Conference on Learning Theory (COLT 2019), PMLR 99, 1772–1798, Section 2. <https://proceedings.mlr.press/v99/ji19a.html>
