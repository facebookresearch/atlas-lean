# Wirtinger flow objective and complex gradient

Wirtinger flow avoids lifting to $n \times n$ matrices by applying first-order gradient descent directly in signal space $\mathbb{C}^n$ to the smooth non-convex quartic intensity-loss objective, using the Wirtinger derivative with respect to $\bar{z}$ to define steepest descent for real-valued functions of complex variables.

Let $n, m \ge 1$, let $a_1, \dots, a_m \in \mathbb{C}^n$ be measurement vectors, and let $y_j = |\langle a_j, x_0 \rangle|^2 \ge 0$ ($j = 1, \dots, m$) be the observed intensities of a target signal $x_0 \in \mathbb{C}^n$. The **Wirtinger flow objective** is the smooth non-convex function $f \colon \mathbb{C}^n \to [0, \infty)$ given by

$$
f(z) = \frac{1}{2m} \sum_{j=1}^m \bigl(|\langle a_j, z \rangle|^2 - y_j\bigr)^2.
$$

Because $f$ is real-valued and not holomorphic on $\mathbb{C}^n$, its steepest-ascent direction is given by the **Wirtinger gradient** $\nabla f(z) = \frac{\partial f}{\partial \bar{z}}(z) = (\frac{\partial f}{\partial z}(z))^*$ (satisfying the first-order expansion $f(z + h) = f(z) + 2\operatorname{Re}\langle \nabla f(z), h \rangle + O(\|h\|_2^2)$):

$$
\nabla f(z) = \frac{1}{m} \sum_{j=1}^m \bigl(|\langle a_j, z \rangle|^2 - y_j\bigr)\,(a_j a_j^*) z.
$$

Given an initial estimate $z_0 \in \mathbb{C}^n \setminus \{0\}$ and a step-size schedule $(\mu_k)_{k \ge 1}$ with $\mu_k > 0$, the **Wirtinger flow iteration** updates

$$
z_{k+1} = z_k - \frac{\mu_{k+1}}{\|z_0\|_2^2}\,\nabla f(z_k), \qquad k = 0, 1, 2, \dots
$$

(Over $\mathbb{R}^n$, the analogous real quartic objective $f(z) = \frac{1}{4m} \sum_{j=1}^m (\langle a_j, z \rangle^2 - y_j)^2$ has the identical gradient formula $\nabla f(z) = \frac{1}{m} \sum_{j=1}^m (\langle a_j, z \rangle^2 - y_j)(a_j a_j^T) z$.)

## Depends on

- [Phase retrieval problem and quotient metric](../phase-retrieval/phase-retrieval-problem-and-quotient-metric.md)
- [The Wirtinger derivative with respect to z̄](../../complex-analysis/several-complex-variables/hartogs-extension-theorem/bar-deriv.md)

## Proof depends on

- [Phase retrieval problem and quotient metric](../phase-retrieval/phase-retrieval-problem-and-quotient-metric.md)
- [The Wirtinger derivative with respect to z̄](../../complex-analysis/several-complex-variables/hartogs-extension-theorem/bar-deriv.md)

## Sources

- E. J. Candès, X. Li, and M. Soltanolkotabi, *Phase retrieval via Wirtinger flow: Theory and algorithms*, IEEE Trans. Inform. Theory 61 (2015), 1985–2007, §2 and §6, [doi:10.1109/TIT.2015.2399924](https://doi.org/10.1109/TIT.2015.2399924).
