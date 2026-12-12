# Burger–Osher linear Bregman-distance convergence rate under a range source condition

Under the range-type source condition $\xi^\dagger = A^* w \in \partial \mathcal{R}(x^\dagger)$ for a convex regularizer $\mathcal{R}$, variational Tikhonov regularization with $\alpha(\delta) \asymp \delta$ achieves an $O(\delta)$ convergence rate in the generalized Bregman distance.

**Theorem (Burger–Osher, 2004).** Let $X$ be a real Banach space, $Y$ a real Hilbert space, $A : X \to Y$ a bounded linear operator with adjoint $A^* : Y \to X^*$, and $\mathcal{R} : X \to [0, \infty]$ a proper convex functional. Let $x^\dagger \in \mathcal{D}(\mathcal{R})$ satisfy $A x^\dagger = y^\dagger$ and the **range-type source condition**

$$
\exists\, w \in Y \quad \text{such that} \quad \xi^\dagger := A^* w \in \partial \mathcal{R}(x^\dagger).
$$

Suppose $\delta > 0$, $\|y^\delta - y^\dagger\|_Y \le \delta$, $\alpha > 0$, and $x_\alpha^\delta \in X$ minimizes $J_\alpha(x; y^\delta) = \frac{1}{2}\|A x - y^\delta\|_Y^2 + \alpha \mathcal{R}(x)$. Then

$$
D_{\mathcal{R}}^{\xi^\dagger}(x_\alpha^\delta, x^\dagger) \le \frac{\delta^2}{2\alpha} + \frac{\alpha}{2} \|w\|_Y^2 + \delta \|w\|_Y,
$$

and the data residual satisfies $\|A x_\alpha^\delta - y^\delta\|_Y \le \delta + 2\alpha \|w\|_Y$. In particular, for any fixed $c > 0$, choosing $\alpha(\delta) = c \delta$ yields the linear Bregman-distance rate $D_{\mathcal{R}}^{\xi^\dagger}(x_{\alpha(\delta)}^\delta, x^\dagger) = O(\delta)$.

**Proof.** By minimality of $x_\alpha^\delta$ against $x^\dagger$,

$$
\frac{1}{2}\|A x_\alpha^\delta - y^\delta\|_Y^2 + \alpha \mathcal{R}(x_\alpha^\delta) \le \frac{1}{2}\|A x^\dagger - y^\delta\|_Y^2 + \alpha \mathcal{R}(x^\dagger) \le \frac{\delta^2}{2} + \alpha \mathcal{R}(x^\dagger).
$$

Subtracting $\alpha \mathcal{R}(x^\dagger) + \alpha \langle A^* w, x_\alpha^\delta - x^\dagger \rangle$ from both sides gives

$$
\frac{1}{2}\|A x_\alpha^\delta - y^\delta\|_Y^2 + \alpha D_{\mathcal{R}}^{\xi^\dagger}(x_\alpha^\delta, x^\dagger) \le \frac{\delta^2}{2} - \alpha \langle w, A(x_\alpha^\delta - x^\dagger) \rangle.
$$

Writing $A(x_\alpha^\delta - x^\dagger) = (A x_\alpha^\delta - y^\delta) + (y^\delta - y^\dagger)$ and applying Cauchy–Schwarz and Young's inequality $-\alpha \langle w, A x_\alpha^\delta - y^\delta \rangle \le \frac{1}{2}\|A x_\alpha^\delta - y^\delta\|_Y^2 + \frac{1}{2}\alpha^2 \|w\|_Y^2$ cancels the residual term on the left and gives $\alpha D_{\mathcal{R}}^{\xi^\dagger}(x_\alpha^\delta, x^\dagger) \le \frac{1}{2}\delta^2 + \frac{1}{2}\alpha^2 \|w\|_Y^2 + \alpha \delta \|w\|_Y$. Dividing by $\alpha > 0$ yields the Bregman bound; completing the square in $\|A x_\alpha^\delta - y^\delta + \alpha w\|_Y^2$ yields the residual bound.

## Depends on

- [Convex variational Tikhonov regularization in Banach spaces](variational-tikhonov-regularization-banach.md)
- [Generalized subdifferential Bregman distance](generalized-bregman-distance.md)

## Proof depends on

- [Convex variational Tikhonov regularization in Banach spaces](variational-tikhonov-regularization-banach.md)
- [Generalized subdifferential Bregman distance](generalized-bregman-distance.md)

## Sources

- M. Burger and S. Osher, [*Convergence rates of convex variational regularization*](https://doi.org/10.1088/0266-5611/20/5/005), Inverse Problems 20(5) (2004), 1411–1421: Section 3.
