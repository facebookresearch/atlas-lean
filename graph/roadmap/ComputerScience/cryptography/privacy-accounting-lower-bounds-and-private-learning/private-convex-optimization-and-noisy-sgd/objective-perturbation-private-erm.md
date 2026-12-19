# Differentially private empirical risk minimization by objective perturbation

Chaudhuri, Monteleoni and Sarwate proved that adding a random linear term to a regularized empirical risk objective, with an extra quadratic term when needed, makes its minimizer differentially private.

**Theorem (Chaudhuri–Monteleoni–Sarwate, 2011).** Let $n \ge 1$, $\Lambda > 0$, $\varepsilon_p > 0$ and $c > 0$. Training data are $D = \{(x_i, y_i)\}_{i=1}^n$ with $x_i \in \mathbb{R}^d$, $\lVert x_i \rVert_2 \le 1$ and $y_i \in \{-1, +1\}$, and two datasets are neighbours if they have the same size and differ in one pair. Let $N : \mathbb{R}^d \to \mathbb{R}$ be $1$-strongly convex and twice differentiable, and let the loss be $\ell(f^{\top} x, y) = \ell(y f^{\top} x)$ for a convex twice differentiable $\ell : \mathbb{R} \to \mathbb{R}$ with $\lvert \ell'(z) \rvert \le 1$ and $\lvert \ell''(z) \rvert \le c$ for all $z$. Put $J(f, D) = \frac{1}{n} \sum_i \ell(y_i f^{\top} x_i) + \Lambda N(f)$. Algorithm 2 (objective perturbation) sets $\varepsilon_p' = \varepsilon_p - \log\big(1 + \frac{2c}{n\Lambda} + \frac{c^2}{n^2 \Lambda^2}\big)$; if $\varepsilon_p' > 0$ it sets $\Delta = 0$, and otherwise it sets $\Delta = \frac{c}{n(e^{\varepsilon_p/4} - 1)} - \Lambda$ and $\varepsilon_p' = \varepsilon_p/2$. It draws $b \in \mathbb{R}^d$ with density proportional to $\exp(-\varepsilon_p' \lVert b \rVert_2/2)$ and outputs

$$
f_{\mathrm{priv}} = \operatorname*{arg\,min}_{f \in \mathbb{R}^d}\ J(f, D) + \frac{1}{n} b^{\top} f + \frac{\Delta}{2} \lVert f \rVert_2^2 .
$$

Then Algorithm 2 is $\varepsilon_p$-differentially private.

## Expansion

The perturbed objective is strictly convex, so for each $D$ the map from $b$ to $f_{\mathrm{priv}}$ is a bijection, with inverse given by the first-order condition $b = -n \Lambda \nabla N(f) - \sum_i y_i \ell'(y_i f^{\top} x_i) x_i - n \Delta f$. The density of $f_{\mathrm{priv}}$ is therefore the noise density at this $b$ times the absolute Jacobian determinant of the inverse map. For neighbours $D, D'$ the two values of $b$ differ by at most $2$ in norm because $\lvert \ell' \rvert \le 1$ and $\lVert x_i \rVert \le 1$, contributing a factor $e^{\varepsilon_p'}$. The two Jacobians differ by a matrix of rank at most two with eigenvalues bounded using $\lvert \ell'' \rvert \le c$ and the lower bound $n(\Lambda + \Delta)$ on the eigenvalues of the Hessian, so their ratio is at most $(1 + \frac{c}{n(\Lambda + \Delta)})^2$; the two branches of the algorithm make this factor at most $e^{\varepsilon_p - \varepsilon_p'}$. The paper's generalization bounds for the output are separate results with their own quantifiers.

Key unstated prerequisites needed before this node is ready for formalization:

- Strong convexity, the first-order optimality condition, and the change-of-variables formula for densities.
- Determinant bounds for rank-two perturbations of positive definite matrices.
- The noise density proportional to $\exp(-\beta \lVert b \rVert_2)$ and the replacement-neighbour model.

## Depends on

- [Differential privacy](../../differential-privacy/differentially-private.md)

## Proof depends on

- [Differential privacy](../../differential-privacy/differentially-private.md)

## Sources

- K. Chaudhuri, C. Monteleoni and A. D. Sarwate, "Differentially private empirical risk minimization", *Journal of Machine Learning Research* 12 (2011), 1069–1109, [https://jmlr.org/papers/v12/chaudhuri11a.html](https://jmlr.org/papers/v12/chaudhuri11a.html) (Algorithm 2 and Theorem 9, with the setting of §2).
