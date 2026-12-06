# Feasibility, regularity, and safety of the CLF–CBF quadratic program

Under unconstrained control inputs $u \in \mathbb{R}^m$, the relaxed CLF–CBF–QP is uniquely solvable at every state where the CBF condition is feasible, yields a locally Lipschitz feedback law whenever $L_g h(x) \ne 0$ and the problem data are locally Lipschitz, and guarantees forward invariance of the safe set $C = \{x : h(x) \ge 0\}$.

Consider the CLF–CBF–QP on an open domain $D \subseteq \mathbb{R}^n$ with $H \succ 0$, $p > 0$, and locally Lipschitz data $f, g, k_0, L_f V, L_g V, L_f h, L_g h$, and $\alpha \circ h$.

1. **Conditional pointwise feasibility and uniqueness.** At every $x \in D$ where the CBF inequality admits at least one $u \in \mathbb{R}^m$ (in particular, at every $x$ with $L_g h(x) \ne 0$, or with $L_g h(x) = 0$ and $L_f h(x) + \alpha(h(x)) \ge 0$), the CLF–CBF–QP has a nonempty closed convex feasible set and a **unique** minimizer $(u^\star(x), \delta^\star(x)) \in \mathbb{R}^m \times \mathbb{R}$.

2. **Local Lipschitz regularity and forward invariance.** Assume that $L_g h(x) \ne 0$ for every $x \in D$. Then the linear independence constraint qualification (LICQ) holds for the two linear inequality constraints at every $x \in D$ (because the CLF constraint row $(L_g V(x), -1)$ and the CBF constraint row $(-L_g h(x), 0)$ are linearly independent whenever $L_g h(x) \ne 0$), the closed-form KKT solution $x \mapsto (u^\star(x), \delta^\star(x))$ is locally Lipschitz continuous on $D$, and every closed-loop solution of $\dot x = f(x) + g(x) u^\star(x)$ starting in $C = \{x \in D : h(x) \ge 0\}$ remains in $C$ on its entire maximal interval of existence.

**Proof.** For any $u$ satisfying the CBF constraint, choosing $\delta = \max(0, L_f V(x) + L_g V(x) u + c V(x))$ yields a feasible pair $(u, \delta)$; strict convexity and coercivity of the quadratic objective in $(u, \delta)$ (since $H \succ 0, p > 0$) on the nonempty closed convex feasible polyhedron guarantee a unique global minimizer, proving part 1. For part 2, the constraint Jacobian in $(u, \delta)$ is $\begin{bmatrix} L_g V(x) & -1 \\ -L_g h(x) & 0 \end{bmatrix}$, which has full row rank $2$ whenever $L_g h(x) \ne 0$. Solving the two-constraint strictly convex QP KKT system explicitly over its four active-set regions yields a piecewise-smooth continuous map whose pieces are rational functions of the locally Lipschitz data with strictly positive Gram determinants (bounded below locally by $\frac{1}{p}\|H^{-1/2} L_g h(x)^\top\|_2^2 > 0$ when both constraints are active, and $\|H^{-1/2} L_g h(x)^\top\|_2^2 > 0$ when only the CBF is active), hence locally Lipschitz on $D$. Because $u^\star$ is locally Lipschitz and satisfies $L_f h(x) + L_g h(x) u^\star(x) \ge -\alpha(h(x))$ on $D$, the CBF forward-invariance theorem ensures $x(t) \in C$ for all $t$ on the maximal interval of existence.

## Depends on

- [CLF–CBF quadratic program for unified stabilization and safety](clf-cbf-quadratic-program-unified-control.md)
- [Control barrier functions keep the safe set forward invariant](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)

## Proof depends on

- [CLF–CBF quadratic program for unified stabilization and safety](clf-cbf-quadratic-program-unified-control.md)
- [Control barrier functions keep the safe set forward invariant](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)
- [Karush–Kuhn–Tucker conditions for convex optimization](../../../Analysis/convex-analysis-and-variations/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md)

## Sources

- A. D. Ames, X. Xu, J. W. Grizzle, and P. Tabuada, *Control Barrier Function Based Quadratic Programs for Safety Critical Systems*, IEEE Transactions on Automatic Control 62(8) (2017), 3861–3876, [doi:10.1109/TAC.2016.2638961](https://doi.org/10.1109/TAC.2016.2638961), local Lipschitz continuity and safety of CLF–CBF–QP controllers.
- A. D. Ames, S. Coogan, M. Egerstedt, G. Notomista, K. Sreenath, and P. Tabuada, *Control Barrier Functions: Theory and Applications*, Proceedings of the 18th European Control Conference (ECC), 2019, 3420–3431, [doi:10.23919/ecc.2019.8796030](https://doi.org/10.23919/ecc.2019.8796030), CLF–CBF–QP feasibility and safety.
