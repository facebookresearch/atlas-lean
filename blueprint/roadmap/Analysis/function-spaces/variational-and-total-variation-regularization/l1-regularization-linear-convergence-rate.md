# Linear convergence rate for sparse $\ell^1$ regularization under strict dual certificates

For a finitely supported exact solution $x^\dagger \in \ell^1(\mathbb{N})$, $\ell^1$ variational regularization attains the linear $O(\delta)$ norm convergence rate $\|x_{\alpha(\delta)}^\delta - x^\dagger\|_{\ell^1} = O(\delta)$ whenever $K$ is injective on the support and admits a strict dual certificate $K^* w \in \partial \|\cdot\|_{\ell^1}(x^\dagger)$.

**Theorem (Grasmair–Haltmeier–Scherzer, 2008; Lorenz, 2008).** Let $Y$ be a real Hilbert space, let $K : \ell^2(\mathbb{N}) \to Y$ be a bounded linear operator, and let $x^\dagger \in \ell^1(\mathbb{N})$ have finite support $I := \{i \in \mathbb{N} : x^\dagger_i \ne 0\}$. Assume:

1. **Finite-basis injectivity:** the restriction of $K$ to the finite-dimensional subspace $V_I := \{x \in \ell^2(\mathbb{N}) : x_i = 0 \text{ for } i \notin I\}$ is injective;
2. **Strict range source condition (dual certificate):** there exists $w \in Y$ such that $\xi^\dagger := K^* w \in \partial \|\cdot\|_{\ell^1}(x^\dagger)$ satisfies $|\xi^\dagger_i| < 1$ for all $i \notin I$ (since $K^* w \in \ell^2(\mathbb{N}) \subset c_0(\mathbb{N})$, this automatically gives $\eta := \sup_{i \notin I} |\xi^\dagger_i| < 1$).

Then for noisy data $\|y^\delta - K x^\dagger\|_Y \le \delta$ ($\delta > 0$) and $\alpha(\delta) = c \delta$ ($c > 0$), every minimizer $x_\alpha^\delta$ of $\frac{1}{2}\|K x - y^\delta\|_Y^2 + \alpha \|x\|_{\ell^1}$ satisfies

$$
\|x_{\alpha(\delta)}^\delta - x^\dagger\|_{\ell^1} \le C \delta
$$

for a constant $C < \infty$ depending only on $K$, $I$, $\|w\|_Y$, $\eta$, and $c$ (in contrast to the $O(\sqrt{\delta})$ ceiling of quadratic Tikhonov regularization under $\nu = 1/2$).

**Proof sketch.** By the Burger–Osher theorem, $\alpha(\delta) = c \delta$ yields $D_{\|\cdot\|_1}^{\xi^\dagger}(x_\alpha^\delta, x^\dagger) = O(\delta)$ and $\|K(x_\alpha^\delta - x^\dagger)\|_Y = O(\delta)$. On $I^c$, $\xi^\dagger_i x^\dagger_i = 0$ and $|\xi^\dagger_i| \le \eta < 1$, so $(1 - \eta)\sum_{i \notin I} |x_{\alpha, i}^\delta| \le D_{\|\cdot\|_1}^{\xi^\dagger}(x_\alpha^\delta, x^\dagger) = O(\delta)$, controlling the off-support $\ell^1$ norm linearly in $\delta$. On the finite-dimensional subspace $V_I$, injectivity gives $m \|P_I(x_\alpha^\delta - x^\dagger)\|_{\ell^1} \le \|K P_I(x_\alpha^\delta - x^\dagger)\|_Y \le \|K(x_\alpha^\delta - x^\dagger)\|_Y + \|K\|\,\|P_{I^c} x_\alpha^\delta\|_{\ell^1} = O(\delta)$. Summing both parts gives $\|x_\alpha^\delta - x^\dagger\|_{\ell^1} = O(\delta)$.

## Depends on

- [Sparsity-promoting $\ell^p$ variational regularization on sequence spaces](l1-sparse-regularization-variational-model.md)
- [Burger–Osher linear Bregman-distance convergence rate under a range source condition](burger-osher-range-source-condition-rate.md)

## Proof depends on

- [Sparsity-promoting $\ell^p$ variational regularization on sequence spaces](l1-sparse-regularization-variational-model.md)
- [Burger–Osher linear Bregman-distance convergence rate under a range source condition](burger-osher-range-source-condition-rate.md)

## Sources

- M. Grasmair, M. Haltmeier, and O. Scherzer, [*Sparse regularization with $\ell^q$ penalty term*](https://doi.org/10.1088/0266-5611/24/5/055020), Inverse Problems 24(5) (2008), 055020: Section 3.
- D. A. Lorenz, [*Convergence rates and source conditions for Tikhonov regularization with sparsity constraints*](https://doi.org/10.1515/JIIP.2008.025), J. Inverse Ill-Posed Probl. 16(5) (2008), 463–478.
