# Volterra–Lyapunov stability and global convergence to saturated equilibria

If an $n$-species Lotka–Volterra interaction matrix $A$ is diagonally stable ($D A + A^\top D \prec 0$ for some positive diagonal matrix $D$), then for every intrinsic growth vector $r \in \mathbb{R}^n$ there exists a unique nonnegative saturated equilibrium $\hat{x} \in \mathbb{R}_{\ge 0}^n$ that globally attracts every interior trajectory.

**Setting.** Consider the generalized $n$-species Lotka–Volterra system $\dot{x}_i = x_i(r_i + (A x)_i)$ on $\mathbb{R}_{\ge 0}^n$. Call a nonnegative equilibrium $\hat{x} \in \mathbb{R}_{\ge 0}^n$ **saturated** (uninvadable) if for every $i \in \{1, \dots, n\}$,

$$\hat{x}_i > 0 \implies r_i + (A\hat{x})_i = 0, \qquad \hat{x}_i = 0 \implies r_i + (A\hat{x})_i \le 0.$$

Call $A$ **Volterra–Lyapunov stable** (diagonally stable) if there exists a diagonal matrix $D = \operatorname{diag}(d_1, \dots, d_n)$ with $d_i > 0$ such that $D A + A^\top D$ is negative definite.

**Theorem (Takeuchi–Adachi global convergence).** Assume $A$ is Volterra–Lyapunov stable. Then for every $r \in \mathbb{R}^n$:

1. **Unique saturated equilibrium:** The linear complementarity problem $\hat{x} \ge 0$, $r + A\hat{x} \le 0$, $\hat{x}^\top (r + A\hat{x}) = 0$ has a unique solution $\hat{x} \in \mathbb{R}_{\ge 0}^n$.
2. **Global attraction from the interior:** Every solution $x(t)$ starting at $x(0) \in \mathbb{R}_{>0}^n$ exists globally on $[0, \infty)$ and satisfies $\lim_{t \to \infty} x(t) = \hat{x}$, proved via the strict Lyapunov function

$$V(x) = \sum_{i : \hat{x}_i > 0} d_i \left(x_i - \hat{x}_i - \hat{x}_i \ln\frac{x_i}{\hat{x}_i}\right) + \sum_{i : \hat{x}_i = 0} d_i\, x_i.$$

This extends Goh's interior stability theorem to arbitrary growth vectors $r$, including regimes where some species go extinct and the attractor lies on $\partial \mathbb{R}_{\ge 0}^n$.

## Depends on

- [Generalized n-species Lotka–Volterra system and permanence](generalized-n-species-lotka-volterra-system.md)
- [Diagonal stability and global stability of Lotka–Volterra equilibria](../goh-volterra-lyapunov-diagonal-stability-implies-global-stability-of-t.md)

## Proof depends on

- [Generalized n-species Lotka–Volterra system and permanence](generalized-n-species-lotka-volterra-system.md)
- [Diagonal stability and global stability of Lotka–Volterra equilibria](../goh-volterra-lyapunov-diagonal-stability-implies-global-stability-of-t.md)

## Sources

- Y. Takeuchi and N. Adachi, "The existence of globally stable equilibria of ecosystems of the generalized Volterra type", *Journal of Mathematical Biology* 10(4) (1980), 401–415, Theorem 3. <https://doi.org/10.1007/bf00276098>
- J. Hofbauer and K. Sigmund, *Evolutionary Games and Population Dynamics*, Cambridge University Press (1998), Ch. 15, Theorems 15.3.1–15.3.2. <https://doi.org/10.1017/cbo9781139173179>
