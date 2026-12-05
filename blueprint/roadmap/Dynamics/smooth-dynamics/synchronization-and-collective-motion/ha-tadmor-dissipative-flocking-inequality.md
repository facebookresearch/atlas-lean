# Ha–Tadmor dissipative flocking inequality

Along any global solution of the Cucker–Smale system with positive nonincreasing weight $\psi$ and coupling $\lambda > 0$, the $L^2$ fluctuation norms $(X(t), V(t))$ satisfy coupled dissipative inequalities making $\mathcal{E}(t) = V(t) + \lambda \int_0^{X(t)} \psi(\sqrt{2} s)\, ds$ nonincreasing.

## Statement

Let $(x(t), v(t))$ be a global $C^1$ solution of the $N$-agent Cucker–Smale system ($N \ge 2$, $\lambda > 0$) with bounded continuous nonincreasing weight $\psi : [0, \infty) \to (0, \infty)$, and let $X(t), V(t) \ge 0$ be the $L^2$ position and velocity fluctuation norms. Then:

1. (**Exact energy dissipation and norm bounds.**) For all $t \ge 0$,

    $$
    \frac{d}{dt} X(t)^2 \le 2\, X(t) V(t), \qquad \frac{d}{dt} V(t)^2 \le -2\lambda\, \psi\bigl(\sqrt{2}\, X(t)\bigr)\, V(t)^2.
    $$

    In particular, $V(t)$ is nonincreasing on $[0, \infty)$, and at every $t \ge 0$ where $X(t) > 0$ (respectively $V(t) > 0$), $\dot{X}(t) \le V(t)$ (respectively $\dot{V}(t) \le -\lambda \psi(\sqrt{2} X(t)) V(t)$).

2. (**Ha–Liu Lyapunov monotonicity.**) The continuous functional

    $$
    \mathcal{E}(t) = V(t) + \lambda \int_0^{X(t)} \psi(\sqrt{2}\, s)\, ds
    $$

    is nonincreasing on $[0, \infty)$: for all $t \ge 0$, $\mathcal{E}(t) \le \mathcal{E}(0)$, i.e.,

    $$
    V(t) + \lambda \int_{X(0)}^{X(t)} \psi(\sqrt{2}\, s)\, ds \le V(0).
    $$

## Proof idea

For every $i, j \in \{1, \dots, N\}$, the triangle inequality and $(a + b)^2 \le 2(a^2 + b^2)$ give

$$
\|x_i - x_j\|_2^2 \le 2\bigl(\|x_i - \bar{x}\|_2^2 + \|x_j - \bar{x}\|_2^2\bigr) \le 2 X(t)^2
$$

(for $i \ne j$, both terms appear in the sum $X(t)^2$; for $i = j$, the left side is $0$). Since $\psi$ is nonincreasing, $\psi(\|x_j - x_i\|_2) \ge \psi(\sqrt{2} X(t))$. Differentiating $V(t)^2 = \sum_i \|v_i - \bar{v}\|_2^2$, symmetrizing in $(i, j)$, and applying $\sum_{i,j} \|v_j - v_i\|_2^2 = 2 N V(t)^2$ gives

$$
\frac{d}{dt} V(t)^2 = -\frac{\lambda}{N} \sum_{i,j=1}^N \psi(\|x_j - x_i\|_2) \|v_j - v_i\|_2^2 \le -2\lambda\, \psi(\sqrt{2} X(t))\, V(t)^2.
$$

Similarly, Cauchy–Schwarz yields $\frac{d}{dt} X(t)^2 \le 2 X(t) V(t)$. Combining the two inequalities (via the regularized norms $\sqrt{X^2 + \varepsilon^2}$ and $\sqrt{V^2 + \varepsilon^2}$, then letting $\varepsilon \downarrow 0$) yields $\mathcal{E}(t) \le \mathcal{E}(0)$.

## Depends on

- [Cucker–Smale flocking model](cucker-smale-flocking-model.md)

## Proof depends on

- [Cucker–Smale flocking model](cucker-smale-flocking-model.md)

## Sources

- S.-Y. Ha and E. Tadmor, ["From particle to kinetic and hydrodynamic descriptions of flocking"](https://doi.org/10.3934/krm.2008.1.415), *Kinetic and Related Models* 1 (2008), no. 3, 415–435, Theorem 3.1.
- S.-Y. Ha and J.-G. Liu, ["A simple proof of the Cucker–Smale flocking dynamics and mean-field limit"](https://doi.org/10.4310/CMS.2009.v7.n2.a2), *Communications in Mathematical Sciences* 7 (2009), no. 2, 297–325, Lemma 2.1 and Theorem 2.2.
