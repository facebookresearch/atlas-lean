# Gordon's escape-through-a-mesh inequality

For an i.i.d. standard Gaussian matrix $G \in \mathbb{R}^{m \times n}$ and a subset $T \subset S^{n-1}$ of Gaussian width $w(T)$, Gordon's escape theorem lower-bounds $\mathbb{E}[\inf_{x \in T} \|G x\|_2] \ge \gamma_m - w(T)$ with sub-Gaussian concentration.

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

2. (Escape probability via Gaussian concentration.) Because $G \mapsto \inf_{x \in T} \|G x\|_2$ is $1$-Lipschitz with respect to the Frobenius norm on $\mathbb{R}^{m \times n}$ (since $\bigl|\|G x\|_2 - \|G' x\|_2\bigr| \le \|(G - G') x\|_2 \le \|G - G'\|_F$ for every $x \in S^{n-1}(1)$), whenever $\gamma_m > w(T)$ the random subspace $\ker(G)$ misses $T$ with high probability: for every $t \ge 0$,

$$
\mathbb{P}\Bigl(\inf_{x \in T} \|G x\|_2 \le \gamma_m - w(T) - t\Bigr) \le \exp\Bigl(-\frac{t^2}{2}\Bigr),
$$

and in particular $\mathbb{P}(\ker(G) \cap T \neq \emptyset) \le \exp\bigl(-(\gamma_m - w(T))^2 / 2\bigr)$.

*Proof idea.* Rewrite $\inf_{x \in T} \|G x\|_2 = \inf_{x \in T} \sup_{u \in S^{m-1}} u^\top G x$. Comparing the two centered Gaussian processes $X_{x, u} := u^\top G x$ and $Y_{x, u} := \langle g_m, u\rangle + \langle h, x\rangle$ on $T \times S^{m-1}(1)$ gives $\mathbb{E}[(X_{x, u} - X_{x', u'})^2] - \mathbb{E}[(Y_{x, u} - Y_{x', u'})^2] = -2(1 - \langle x, x'\rangle)(1 - \langle u, u'\rangle) \le 0$, with equality whenever $x = x'$. Applying Gordon's min-max inequality (with $(Y, X)$ in place of $(X, Y)$) yields $\mathbb{E}[\inf_x \sup_u X_{x, u}] \ge \mathbb{E}[\inf_x \sup_u Y_{x, u}] = \mathbb{E}[\|g_m\|_2] - \mathbb{E}[\sup_{x \in T} \langle -h, x\rangle] = \gamma_m - w(T)$.

## Depends on

- [Gordon's min-max Gaussian comparison inequality](gordon-min-max-gaussian-inequality.md): Gordon's min-max Gaussian comparison inequality
- [Concentration of Lipschitz functions of Gaussian variables](../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md): Gaussian Lipschitz concentration for $G \mapsto \inf_{x \in T} \|G x\|_2$

## Proof depends on

- [Gordon's min-max Gaussian comparison inequality](gordon-min-max-gaussian-inequality.md): applying Gordon's expectation min-max bound to $X_{x,u} = u^\top G x$ and $Y_{x,u} = g_m^\top u + h^\top x$
- [Concentration of Lipschitz functions of Gaussian variables](../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md): one-sided sub-Gaussian lower tail for $1$-Lipschitz Frobenius-norm functionals

## Sources

- Y. Gordon, "On Milman's inequality and random subspaces which escape through a mesh in $\mathbb{R}^n$", *Geometric Aspects of Functional Analysis (1986–87)*, Lecture Notes in Mathematics 1317, Springer, 1988, pp. 84–106, Corollary 3.4, [doi:10.1007/BFb0081737](https://doi.org/10.1007/BFb0081737).
- R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018, §9.4, Theorem 9.4.7, [doi:10.1017/9781108231596](https://doi.org/10.1017/9781108231596).
