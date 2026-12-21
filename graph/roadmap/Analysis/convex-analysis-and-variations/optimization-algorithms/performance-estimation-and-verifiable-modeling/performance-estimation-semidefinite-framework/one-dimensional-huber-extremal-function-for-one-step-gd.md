# One-dimensional Huber extremal function for one-step gradient descent

For $L > 0$ and $r > 0$, the one-dimensional Huber function $f(x) = \frac{L}{2}x^2$ for $|x| \le r/3$ and $f(x) = \frac{L r}{3}|x| - \frac{L r^2}{18}$ for $|x| > r/3$ belongs to $\mathcal{F}_{0, L}(\mathbb{R})$ and attains exact equality $f(x_1) - f(x_\star) = \frac{L}{6}r^2$ after one step of gradient descent from $x_0 = r$ with step size $1/L$.

Let $L > 0$ and $r > 0$, and define $f \colon \mathbb{R} \to \mathbb{R}$ by

$$
f(x) := \begin{cases} \dfrac{L}{2} x^2 & \text{if } |x| \le \dfrac{r}{3}, \\[8pt] \dfrac{L r}{3} |x| - \dfrac{L r^2}{18} & \text{if } |x| > \dfrac{r}{3}. \end{cases}
$$

**Membership in $\mathcal{F}_{0, L}(\mathbb{R})$:** At $|x| = r/3$, both branches match in value ($\frac{L r^2}{18}$) and in derivative ($\pm \frac{L r}{3}$). Thus $f$ is $C^1$ on $\mathbb{R}$ with derivative $f'(x) = L x$ for $|x| \le r/3$ and $f'(x) = \frac{L r}{3}\operatorname{sgn}(x)$ for $|x| > r/3$. Since $f'$ is nondecreasing and $L$-Lipschitz on $\mathbb{R}$, $f$ is convex and $L$-smooth, so $f \in \mathcal{F}_{0, L}(\mathbb{R})$ with unique global minimizer $x_\star = 0$ and $f(x_\star) = 0$.

**Exact attainment at $N = 1$:** Starting from $x_0 = r > r/3$ (so $|x_0 - x_\star| = r$), we have $g_0 = f'(r) = \frac{L r}{3}$ and $f(x_0) = \frac{5 L r^2}{18}$. One gradient step with step size $1/L$ gives

$$
x_1 = x_0 - \frac{1}{L} g_0 = r - \frac{r}{3} = \frac{2 r}{3} > \frac{r}{3}, \qquad g_1 = f'(x_1) = \frac{L r}{3},
$$

and therefore

$$
f(x_1) - f(x_\star) = \frac{L r}{3}\cdot \frac{2 r}{3} - \frac{L r^2}{18} = \frac{4 - 1}{18} L r^2 = \frac{L}{6} r^2.
$$

**Complementary slackness:** All three interpolation residuals $Q_{0, 1}, Q_{\star, 0}, Q_{\star, 1}$ and both sum-of-squares terms $(x_0 - x_\star) - \frac{3}{2L}(g_0 + g_1) = r - \frac{3}{2L}\cdot\frac{2Lr}{3} = 0$ and $g_0 - g_1 = 0$ vanish identically. Pulling $f$ back along any unit vector $e \in H$ via $x \mapsto f(\langle x, e \rangle)$ embeds the same extremal witness into any nonzero real Hilbert space $H$.

## Depends on

- [The class of smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-function-class.md)
- [Dual sum-of-squares certificate for one-step gradient descent](one-step-gradient-descent-pep-dual-certificate.md)

## Proof depends on

- [The class of smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-function-class.md)
- [Convexity is monotonicity of the gradient](../../../optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/convex-iff-monotone-gradient.md)
- [Dual sum-of-squares certificate for one-step gradient descent](one-step-gradient-descent-pep-dual-certificate.md)

## Sources

- Y. Drori and M. Teboulle, "Performance of first-order methods for smooth convex minimization: a novel approach," *Mathematical Programming* 145(1–2):451–482, 2014, Section 3.2 and Theorem 3.2, [doi:10.1007/s10107-013-0653-0](https://doi.org/10.1007/s10107-013-0653-0).
- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Section 4.1, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
