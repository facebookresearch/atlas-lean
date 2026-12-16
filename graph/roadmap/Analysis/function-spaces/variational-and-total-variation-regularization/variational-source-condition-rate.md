# Convergence rates under variational source conditions

A variational source condition bounds the linear subgradient pairing by a fraction of the Bregman distance plus a concave index function of the data misfit, yielding unified $O(\varphi(\delta))$ Bregman-distance convergence rates for $1 < p < \infty$ without Hilbert-space spectral decompositions.

**Theorem (Boţ–Hofmann, 2010; Grasmair, 2010; Schuster et al., 2012).** Let $X$ and $Y$ be real Banach spaces, $A : X \to Y$ a bounded linear operator, $\mathcal{R} : X \to [0, \infty]$ a proper convex functional, $1 < p < \infty$, and $x^\dagger \in \mathcal{D}(\mathcal{R})$ with $A x^\dagger = y^\dagger$ and $\xi^\dagger \in \partial \mathcal{R}(x^\dagger)$. Suppose there exist constants $\beta_1 \in [0, 1)$, $\beta_2 > 0$, and an **index function** $\varphi : [0, \infty) \to [0, \infty)$ (continuous, strictly increasing, concave, with $\varphi(0) = 0$) such that for all $x \in \mathcal{D}(\mathcal{R})$,

$$
-\langle \xi^\dagger, x - x^\dagger \rangle_{X^*, X} \le \beta_1 D_{\mathcal{R}}^{\xi^\dagger}(x, x^\dagger) + \beta_2 \varphi\bigl(\|A x - A x^\dagger\|_Y\bigr).
$$

For $s \ge 0$, define $F_\varphi(s) := \sup_{t \ge 0} \bigl(s \varphi(t) - \frac{1}{p 2^{p-1}} t^p\bigr) < \infty$ (finite since $p > 1$ and $\varphi$ is concave). Then for any $\delta > 0$, $\|y^\delta - y^\dagger\|_Y \le \delta$, $\alpha > 0$, and any minimizer $x_\alpha^\delta$ of $J_\alpha(x; y^\delta) = \frac{1}{p}\|A x - y^\delta\|_Y^p + \alpha \mathcal{R}(x)$,

$$
(1 - \beta_1) D_{\mathcal{R}}^{\xi^\dagger}(x_\alpha^\delta, x^\dagger) \le \frac{\delta^p}{p \alpha} + \beta_2 \varphi(2\delta) + \frac{F_\varphi(\alpha \beta_2)}{\alpha}.
$$

Choosing $\alpha(\delta) \asymp \delta^p / \varphi(\delta)$ yields the convergence rate

$$
D_{\mathcal{R}}^{\xi^\dagger}(x_{\alpha(\delta)}^\delta, x^\dagger) = O\bigl(\varphi(\delta)\bigr) \qquad (\delta \to 0^+).
$$

**Proof sketch.** Minimality gives $\frac{1}{p}\|A x_\alpha^\delta - y^\delta\|_Y^p + \alpha D_{\mathcal{R}}^{\xi^\dagger}(x_\alpha^\delta, x^\dagger) \le \frac{1}{p}\delta^p - \alpha \langle \xi^\dagger, x_\alpha^\delta - x^\dagger \rangle$. Inserting the variational source condition and using subadditivity $\varphi(\|A x_\alpha^\delta - A x^\dagger\|_Y) \le \varphi(\|A x_\alpha^\delta - y^\delta\|_Y) + \varphi(\delta)$ together with $\frac{1}{p 2^{p-1}} t^p \le \frac{1}{p} t^p$ separates the noise term from $F_\varphi(\alpha \beta_2) = \sup_{t \ge 0}(\alpha \beta_2 \varphi(t) - \frac{1}{p 2^{p-1}} t^p)$. Concavity of $\varphi$ implies $\varphi(t) \le \varphi(\delta) \max(1, t / \delta)$, which combined with $p > 1$ and $\alpha(\delta) \asymp \delta^p / \varphi(\delta)$ bounds $F_\varphi(\alpha \beta_2) / \alpha$ by $O(\varphi(\delta))$.

## Depends on

- [Convex variational Tikhonov regularization in Banach spaces](variational-tikhonov-regularization-banach.md)
- [Generalized subdifferential Bregman distance](generalized-bregman-distance.md)

## Proof depends on

- [Convex variational Tikhonov regularization in Banach spaces](variational-tikhonov-regularization-banach.md)
- [Generalized subdifferential Bregman distance](generalized-bregman-distance.md)

## Sources

- R. I. Boţ and B. Hofmann, [*An extension of the variational inequality approach for obtaining convergence rates in regularization of nonlinear ill-posed problems*](https://doi.org/10.1216/JIE-2010-22-3-369), J. Integral Equations Appl. 22(3) (2010), 369–392.
- M. Grasmair, [*Generalized Bregman distances and convergence rates for non-convex regularization methods*](https://doi.org/10.1088/0266-5611/26/11/115014), Inverse Problems 26(11) (2010), 115014.
- T. Schuster, B. Kaltenbacher, B. Hofmann, and K. S. Kazimierski, [*Regularization Methods in Banach Spaces*](https://doi.org/10.1515/9783110255720), De Gruyter, 2012: Section 3.2 (generalizing the linear-$\varphi$ variational inequality of Hofmann–Kaltenbacher–Pöschl–Scherzer 2007).
