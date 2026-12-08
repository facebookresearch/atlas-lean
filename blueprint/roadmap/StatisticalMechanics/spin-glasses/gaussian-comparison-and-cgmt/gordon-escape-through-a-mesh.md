# Gordon's escape-through-a-mesh inequality

For an i.i.d. standard Gaussian matrix $G \in \mathbb{R}^{m \times n}$ and a subset $T \subset S^{n-1}$ of Gaussian width $w(T)$, Gordon's escape theorem lower-bounds $\mathbb{E}[\inf_{x \in T} \|G x\|_2] \ge \gamma_m - w(T)$.

Let $m, n \ge 1$ be integers, let $G \in \mathbb{R}^{m \times n}$ have i.i.d. $\mathcal{N}(0, 1)$ entries, and let $T \subset S^{n-1}(1) = \{x \in \mathbb{R}^n : \|x\|_2 = 1\}$ be a nonempty closed subset. Define the *Gaussian width* of $T$ and the expected norm of a standard Gaussian vector $g_m \sim \mathcal{N}(0, I_m)$ by

$$
w(T) := \mathbb{E}\Bigl[\sup_{x \in T} \langle h, x \rangle\Bigr] \quad (h \sim \mathcal{N}(0, I_n)),
\qquad
\gamma_m := \mathbb{E}\bigl[\|g_m\|_2\bigr] = \sqrt{2}\,\frac{\Gamma\bigl((m + 1)/2\bigr)}{\Gamma(m / 2)} \in \biggl[\frac{m}{\sqrt{m + 1}},\, \sqrt{m}\biggr].
$$

**Theorem (Gordon's Escape Through a Mesh, 1988, Corollary 3.4; Vershynin, 2018, §9.4, Theorem 9.4.7).**

1. (Expected minimum singular value restricted to $T$.)

$$
\mathbb{E}\Bigl[\inf_{x \in T} \|G x\|_2\Bigr] \ge \gamma_m - w(T).
$$

## Depends on

- [Gordon's min-max Gaussian comparison inequality](gordon-min-max-gaussian-inequality.md): Gordon's min-max Gaussian comparison inequality
- [Concentration of Lipschitz functions of Gaussian variables](../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md): Gaussian Lipschitz concentration for $G \mapsto \inf_{x \in T} \|G x\|_2$

## Proof depends on

- [Gordon's min-max Gaussian comparison inequality](gordon-min-max-gaussian-inequality.md): applying Gordon's expectation min-max bound to $X_{x,u} = u^\top G x$ and $Y_{x,u} = g_m^\top u + h^\top x$
- [Concentration of Lipschitz functions of Gaussian variables](../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md): one-sided sub-Gaussian lower tail for $1$-Lipschitz Frobenius-norm functionals

## Sources

- Y. Gordon, "On Milman's inequality and random subspaces which escape through a mesh in $\mathbb{R}^n$", *Geometric Aspects of Functional Analysis (1986–87)*, Lecture Notes in Mathematics 1317, Springer, 1988, pp. 84–106, Corollary 3.4, [doi:10.1007/BFb0081737](https://doi.org/10.1007/BFb0081737).
- R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018, §9.4, Theorem 9.4.7, [doi:10.1017/9781108231596](https://doi.org/10.1017/9781108231596).
