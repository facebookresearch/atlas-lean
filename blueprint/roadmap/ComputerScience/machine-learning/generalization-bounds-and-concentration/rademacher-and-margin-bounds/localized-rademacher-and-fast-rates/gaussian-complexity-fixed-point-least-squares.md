# Localized Gaussian complexity fixed-point bound for Gaussian least-squares regression

For fixed-design least-squares regression with i.i.d. $\mathcal{N}(0, \sigma^2)$ noise over a convex function class $\mathcal{F}$, any positive solution $\delta_n$ to the localized Gaussian complexity inequality $\hat{\mathcal{G}}_n(\mathcal{F}^*; \delta^2) / \delta \le \delta / (2\sigma)$ controls the squared error $\|\hat{f} - f^*\|_n^2$ at scale $O(\delta_n^2)$.

Let $n \ge 1$, fix design points $x_1, \dots, x_n \in \mathcal{X}$ with empirical norm $\|g\|_n = \bigl(\frac{1}{n} \sum_{i=1}^n g(x_i)^2\bigr)^{1/2}$, and observe $y_i = f^*(x_i) + w_i$ where $f^* \in \mathcal{F}$ lies in a convex function class $\mathcal{F}$ and $w_1, \dots, w_n \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, \sigma^2)$ with $\sigma > 0$. Let $\mathcal{F}^* = \mathcal{F} - f^*$ be the shifted star-shaped class, and let $\delta_n > 0$ satisfy the critical inequality

$$
\frac{\hat{\mathcal{G}}_n(\mathcal{F}^*; \delta_n^2)}{\delta_n} \le \frac{\delta_n}{2 \sigma}, \qquad \hat{\mathcal{G}}_n(\mathcal{F}^*; \delta^2) = \mathbb{E}_g\left[\sup_{h \in \mathcal{F}^*,\; \|h\|_n \le \delta} \frac{1}{n} \sum_{i=1}^n g_i h(x_i)\right].
$$

Then any least-squares estimator $\hat{f} \in \arg\min_{f \in \mathcal{F}} \frac{1}{n} \sum_{i=1}^n (y_i - f(x_i))^2$ satisfies, for every $t \ge \delta_n$,

$$
\mathbb{P}\bigl(\|\hat{f} - f^*\|_n^2 > 16 t \delta_n\bigr) \le \exp\left(-\frac{n t \delta_n}{2 \sigma^2}\right).
$$

The proof combines the basic inequality $\|\hat{f} - f^*\|_n^2 \le \frac{2}{n} \sum_{i=1}^n w_i (\hat{f}(x_i) - f^*(x_i))$ with star-shaped rescaling onto the empirical $\delta_n$-ball and Gaussian Lipschitz concentration of the supremum.

## Depends on

- [Localized Rademacher and Gaussian complexities](localized-rademacher-and-gaussian-complexity.md)
- [Star-hull of a function class and sub-root functions](star-hull-and-sub-root-function.md)

## Proof depends on

- [Localized Rademacher complexity of a star-shaped class is sub-root](star-hull-localized-rademacher-is-sub-root.md)
- [Concentration of Lipschitz functions of Gaussian variables](../../../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md)

## Sources

- M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge University Press (2019), Theorem 13.5 and Theorem 13.13. <https://doi.org/10.1017/9781108627771>
- V. Koltchinskii, *Local Rademacher complexities and oracle inequalities in risk minimization*, The Annals of Statistics 34(6) (2006), 2593–2656, Section 5. <https://doi.org/10.1214/009053606000001019>
