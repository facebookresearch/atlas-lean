# Exact one-step Drori–Teboulle PEP worst-case bound

In every nonzero real Hilbert space $H$, the exact worst-case objective suboptimality after one step of gradient descent with step size $1/L$ over $L$-smooth convex functions with $\|x_0 - x_\star\| \le R$ ($L > 0$, $R \ge 0$) is $\frac{L}{6}R^2$.

Let $H$ be a nonzero real Hilbert space, let $L > 0$, and let $R \ge 0$. Consider one step of gradient descent $x_1 = x_0 - \frac{1}{L}\nabla f(x_0)$. Then

$$
\sup_{f \in \mathcal{F}_{0, L}(H),\; x_0, x_\star \in H} \bigl\{\, f(x_1) - f(x_\star) : \nabla f(x_\star) = 0,\; \|x_0 - x_\star\| \le R \,\bigr\} = \frac{L}{6} R^2,
$$

and the supremum is attained.

Proof: for $R = 0$, $x_0 = x_\star$ forces $g_0 = 0$, $x_1 = x_\star$, and $f(x_1) - f(x_\star) = 0$. For $R > 0$, the dual sum-of-squares certificate establishes $f(x_1) - f(x_\star) \le \frac{L}{6}\|x_0 - x_\star\|^2 \le \frac{L}{6}R^2$ for every $f \in \mathcal{F}_{0, L}(H)$. Conversely, picking any unit vector $e \in H$ (which exists since $H \neq \{0\}$) and defining $F(x) := f(\langle x, e \rangle)$ using the one-dimensional Huber extremal function with $r = R$ gives $F \in \mathcal{F}_{0, L}(H)$, minimizer $x_\star = 0$, initial point $x_0 = R e$ with $\|x_0 - x_\star\| = R$, and $F(x_1) - F(x_\star) = \frac{L}{6}R^2$. This strictly sharpens the classical descent-lemma bound $\frac{L}{2}R^2$ by an exact factor of $3$.

## Depends on

- [The Performance Estimation Problem](performance-estimation-problem.md)
- [Dual sum-of-squares certificate for one-step gradient descent](one-step-gradient-descent-pep-dual-certificate.md)
- [One-dimensional Huber extremal function for one-step gradient descent](one-dimensional-huber-extremal-function-for-one-step-gd.md)

## Proof depends on

- [Dual sum-of-squares certificate for one-step gradient descent](one-step-gradient-descent-pep-dual-certificate.md)
- [One-dimensional Huber extremal function for one-step gradient descent](one-dimensional-huber-extremal-function-for-one-step-gd.md)

## Sources

- Y. Drori and M. Teboulle, "Performance of first-order methods for smooth convex minimization: a novel approach," *Mathematical Programming* 145(1–2):451–482, 2014, Theorems 3.1–3.2 (case $N = 1$, unit normalized step $h = 1$, i.e. physical step $1/L$), [doi:10.1007/s10107-013-0653-0](https://doi.org/10.1007/s10107-013-0653-0).
- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Section 4.1, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
