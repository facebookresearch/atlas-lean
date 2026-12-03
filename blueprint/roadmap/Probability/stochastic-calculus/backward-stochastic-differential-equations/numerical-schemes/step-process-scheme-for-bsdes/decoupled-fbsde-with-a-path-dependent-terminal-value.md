# Decoupled FBSDE with a path-dependent terminal value

Let $T > 0$, let $W$ be a real Brownian motion on a complete probability space $(\Omega, \mathcal F, P)$ and $(\mathcal F_t)_{0 \le t \le T}$ its
[augmented filtration](../../is-augmented-brownian-filtration.md). Let $D^d$ be the space of càdlàg functions $[0, T] \to \mathbb{R}^d$. A
functional $\Phi : D^d \to \mathbb{R}$ is *$L^\infty$-Lipschitz* if there is $K$ with $|\Phi(x_1) - \Phi(x_2)| \le K\sup_{0 \le t \le T}|x_1(t) - x_2(t)|$ for
all $x_1, x_2 \in D^d$; examples are $\Phi(x) = \max_{t \le T}|x(t)|$ (lookback) and $\Phi(x) = \int_0^T x(t)\,dt$ for $d = 1$ (Asian).

Let $b : [0, T] \times \mathbb{R}^d \to \mathbb{R}^d$, $\sigma : [0, T] \times \mathbb{R}^d \to \mathbb{R}^d$ and $f : [0, T] \times \mathbb{R}^d \times \mathbb{R} \times \mathbb{R}$ $\to \mathbb{R}$ be
deterministic, $\frac12$-Hölder continuous in $t$ and Lipschitz continuous in the other variables, uniformly, and let $\Phi$ be
$L^\infty$-Lipschitz; take one constant $K$ for all Lipschitz constants with

$$
\begin{aligned}
&\sup_{t \le T}\{|b(t, 0)| + |\sigma(t, 0)| + |f(t, 0, 0, 0)|\} \\
&\quad + |\Phi(0)| \le K
\end{aligned}
$$

(Zhang's Assumption 2.3). For $x \in \mathbb{R}^d$, a *solution* of the
decoupled forward–backward equation

$$
X_t = x + \int_0^t b(s, X_s)\,ds + \int_0^t\sigma(s, X_s)\,dW_s,\qquad
Y_t = \Phi(X) + \int_t^T f(s, X_s, Y_s, Z_s)\,ds - \int_t^T Z_s\,dW_s,
$$

is a triple $(X, Y, Z)$ of $(\mathcal F_t)$-adapted processes such that $X$ is continuous and satisfies the first equation, each coordinate
integral being the [localized Itô integral](../../../it-integral/localized-ito-integral-and-integrals-up-to-stopp.md) against $W$, and $(Y, Z)$ is a
[solution of the one-dimensional BSDE](../../is-bsdesolution.md) on $[0, T]$ with generator $g(t, \omega, y, z) = f(t, X_t(\omega), y, z)$
and terminal value $\Phi(X)$.

## Depends on

- [Augmented Brownian filtration](../../is-augmented-brownian-filtration.md)
- [Localized Itô integral and integrals up to stopping times](../../../it-integral/localized-ito-integral-and-integrals-up-to-stopp.md)
- [Solution of a one-dimensional BSDE on $[0, T]$](../../is-bsdesolution.md)

## Proof depends on

None. The two examples are $L^\infty$-Lipschitz by the triangle inequality: $|\max_t|x_1(t)| - \max_t|x_2(t)|| \le \sup_t|x_1(t) - x_2(t)|$, and $|\int_0^T(x_1 - x_2)\,dt| \le T\sup_t|x_1(t) - x_2(t)|$.

## Sources

- J. Zhang, "A numerical scheme for BSDEs", *The Annals of Applied Probability* 14(1):459–488, 2004, <https://doi.org/10.1214/aoap/1075828058>, Section 2: the probability space and filtration, equation (2.1) with $X \in \mathbb{R}^d$ and one-dimensional $W$, $Y$, $Z$, Definition 2.1 ($L^\infty$-Lipschitz functionals and the two examples) and Assumption 2.3.
