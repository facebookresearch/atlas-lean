# Kuznetsov-Makalkin-Taylor-Perelson theorem on nonlinear dynamics of immunogenic tumours: dormancy and sneaking through

In the cytotoxic T lymphocyte–tumour model, the tumour-free state is linearly stable when $ns/d > a$ and unstable when $ns/d < a$; there are at most three tumour equilibria, and for calibrated parameters the model is bistable, explaining dormancy and sneaking through.

Let $E, T \ge 0$ be effector and tumour cell numbers with $\dot E = s + \frac{pET}{g + T} - mET - dE$, $\dot T = aT(1 - bT) - nET$, with positive parameters $s, p, g, m, d, a, b, n$. The tumour-free equilibrium is $(s/d, 0)$, and equilibria with $T > 0$ lie on the line $E = a(1 - bT)/n$.

**Theorem (Kuznetsov–Makalkin–Taylor–Perelson 1994).** Under the hypotheses above the Jacobian at $(s/d, 0)$ is triangular with eigenvalues $-d$ and $a - ns/d$, so

$$
\frac{ns}{d} > a \ \Longrightarrow\ (s/d, 0) \text{ locally asymptotically stable}, \qquad \frac{ns}{d} < a \ \Longrightarrow\ (s/d, 0) \text{ unstable},
$$

and there are at most three equilibria with $T > 0$, since substituting the line into the effector equation and multiplying by $g + T$ gives a cubic polynomial equation in $T$. The equality case $ns/d = a$ is nonhyperbolic and not covered. For the parameter values the source estimates from BCL1 lymphoma data, its phase-plane and bifurcation analysis shows bistability between a dormant equilibrium and a large-tumour equilibrium separated by the stable manifold of a saddle, which explains sneaking through; these calibrated conclusions are numerical findings of the source.

## Depends on

None.

## Proof depends on

- [Lyapunov's indirect method (linearized stability), conditional decay form](../../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/global-solution-decay-of-has-fderiv-at.md)
- [Lyapunov's indirect method, instability](../../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/exists-unstable-of-has-fderiv-at.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. CTL–tumour interaction model, its tumour-free equilibrium and the tumour nullcline
2. Triangular Jacobian at the tumour-free state and linearized stability or instability
3. Cubic equation for tumour equilibria and the calibrated bifurcation picture of the source

## Sources

- [V. A. Kuznetsov, I. A. Makalkin, M. A. Taylor and A. S. Perelson, *Nonlinear dynamics of immunogenic tumors: Parameter estimation and global bifurcation analysis*, Bull. Math. Biol. 56 (1994), 295-321](https://doi.org/10.1007/BF02460644)
