# CLF–CBF quadratic program for unified stabilization and safety

The CLF–CBF quadratic program (CLF–CBF–QP) unifies trajectory stabilization and safety-critical set invariance for a control-affine robot by solving a strictly convex quadratic program that enforces the control barrier condition as a hard constraint and the control Lyapunov decay condition as a softly relaxed constraint.

Let $D \subseteq \mathbb{R}^n$ be open, let $f : D \to \mathbb{R}^n$ and $g : D \to \mathbb{R}^{n \times m}$ be locally Lipschitz defining $\dot x = f(x) + g(x) u$ ($u \in \mathbb{R}^m$), let $V : D \to [0, \infty)$ be a $C^1$ ES-CLF on $D$ with decay rate $c > 0$, and let $h : D \to \mathbb{R}$ be a $C^1$ Control Barrier Function defining the safe set $C = \{x \in D : h(x) \ge 0\}$ with extended class-$\mathcal{K}$ function $\alpha : \mathbb{R} \to \mathbb{R}$. Fix a symmetric positive-definite input weight $H \in \mathbb{R}^{m \times m}$, a nominal reference control $k_0 : D \to \mathbb{R}^m$, and a relaxation penalty $p > 0$.

At each state $x \in D$, the **CLF–CBF quadratic program (CLF–CBF–QP)** is the strictly convex optimization problem over $(u, \delta) \in \mathbb{R}^m \times \mathbb{R}$:

$$
\min_{(u, \delta) \in \mathbb{R}^m \times \mathbb{R}} \; \frac{1}{2}(u - k_0(x))^\top H (u - k_0(x)) + \frac{1}{2} p \delta^2
$$

subject to the relaxed CLF stability inequality and the hard CBF safety inequality:

$$
L_f V(x) + L_g V(x) u + c V(x) \le \delta,
$$

$$
L_f h(x) + L_g h(x) u + \alpha(h(x)) \ge 0.
$$

When stabilization conflicts with safety, the unconstrained slack variable $\delta \in \mathbb{R}$ relaxes the Lyapunov decay requirement while preserving hard satisfaction of the barrier inequality (at the optimum $\delta^\star \ge 0$ automatically whenever the CLF constraint is active).

## Depends on

- [Control Lyapunov function for control-affine systems](control-lyapunov-function-for-control-affine-systems.md)
- [Control barrier functions keep the safe set forward invariant](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)

## Proof depends on

- [Control Lyapunov function for control-affine systems](control-lyapunov-function-for-control-affine-systems.md)
- [Control barrier functions keep the safe set forward invariant](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)

## Sources

- A. D. Ames, X. Xu, J. W. Grizzle, and P. Tabuada, *Control Barrier Function Based Quadratic Programs for Safety Critical Systems*, IEEE Transactions on Automatic Control 62(8) (2017), 3861–3876, [doi:10.1109/TAC.2016.2638961](https://doi.org/10.1109/TAC.2016.2638961), CLF–CBF quadratic program formulation.
- A. D. Ames, S. Coogan, M. Egerstedt, G. Notomista, K. Sreenath, and P. Tabuada, *Control Barrier Functions: Theory and Applications*, Proceedings of the 18th European Control Conference (ECC), 2019, 3420–3431, [doi:10.23919/ecc.2019.8796030](https://doi.org/10.23919/ecc.2019.8796030), unifying CLFs and CBFs via quadratic programs.
