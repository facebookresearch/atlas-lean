# Zeroing CBF robustness and input-to-state safety

When a CBF-filtered control-affine system is subject to bounded additive disturbances $\|d(t)\|_2 \le \bar d$, the barrier condition $L_f h + L_g h k(x) \ge -\alpha(h(x))$ guarantees forward invariance of the enlarged set $C_{\bar d} = \{x : h(x) \ge \alpha^{-1}(-L_h \bar d)\}$ (input-to-state safety), with graceful degradation as $\bar d \to 0$.

Let $D \subseteq \mathbb{R}^n$ be open, let $f : D \to \mathbb{R}^n$, $g : D \to \mathbb{R}^{n \times m}$, and $k : D \to \mathbb{R}^m$ be locally Lipschitz, and consider the disturbed closed-loop system

$$
\dot x = f(x) + g(x) k(x) + d(t),
$$

where $d : [0, \infty) \to \mathbb{R}^n$ is continuous (or measurable bounded) with $\|d(t)\|_2 \le \bar d$ for all $t \ge 0$. Let $h : D \to \mathbb{R}$ be $C^1$ with uniformly bounded gradient $\|\nabla h(x)\|_2 \le L_h$ on $D$, let $\alpha : \mathbb{R} \to \mathbb{R}$ be a bijective strictly increasing extended class-$\mathcal{K}_\infty$ function ($\alpha(0) = 0$, $\alpha(\pm\infty) = \pm\infty$), and assume $L_f h(x) + L_g h(x) k(x) \ge -\alpha(h(x))$ for every $x \in D$. Define the inflated safe set

$$
C_{\bar d} = \big\{ x \in D : h(x) \ge -\gamma(\bar d) \big\}, \qquad \gamma(\bar d) = -\alpha^{-1}(-L_h \bar d) \ge 0.
$$

**Theorem (Input-to-State Safety of zeroing CBFs).** Every solution $x(t)$ of the disturbed closed-loop system with $x(0) \in C_{\bar d}$ remains inside $C_{\bar d}$ on its entire maximal interval of existence; in particular, if $\alpha(s) = \kappa s$ ($\kappa > 0$), then $h(x(t)) \ge -(L_h/\kappa)\bar d$ whenever $h(x(0)) \ge -(L_h/\kappa)\bar d$, and the safety violation vanishes linearly as $\bar d \to 0$.

**Proof.** Define the shifted barrier function $\tilde h(x) = h(x) + \gamma(\bar d)$, so $C_{\bar d} = \{x \in D : \tilde h(x) \ge 0\}$. Along any disturbed solution $x(t)$, Cauchy–Schwarz gives $\nabla h(x)^\top d(t) \ge -\|\nabla h\|_2 \|d\|_2 \ge -L_h \bar d$, and hence

$$
\frac{d}{dt}\tilde h(x(t)) = L_f h(x) + L_g h(x) k(x) + \nabla h(x)^\top d(t) \ge -\alpha(h(x)) - L_h \bar d = -\tilde\alpha(\tilde h(x)),
$$

where $\tilde\alpha(s) = \alpha(s - \gamma(\bar d)) + L_h \bar d$ is strictly increasing with $\tilde\alpha(0) = \alpha(-\gamma(\bar d)) + L_h \bar d = 0$. Thus $\tilde\alpha$ is an extended class-$\mathcal{K}$ function and $\tilde h$ satisfies the scalar barrier differential inequality $\dot{\tilde h} \ge -\tilde\alpha(\tilde h)$, so the CBF forward-invariance comparison argument yields $\tilde h(x(t)) \ge 0$ for all $t$ on the maximal interval of existence.

## Depends on

- [Control barrier functions keep the safe set forward invariant](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)

## Proof depends on

- [Control barrier functions keep the safe set forward invariant](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)

## Background

- [Input-to-state stability and ISS-Lyapunov characterization](input-to-state-stability-and-iss-lyapunov-characterization.md): stability analogue of input-to-state safety.

## Sources

- S. Kolathaya and A. D. Ames, *Input-to-State Safety With Control Barrier Functions*, IEEE Control Systems Letters 3(1) (2019), 108–113, [doi:10.1109/lcsys.2018.2853698](https://doi.org/10.1109/lcsys.2018.2853698), input-to-state safety with control barrier functions.
- A. D. Ames, X. Xu, J. W. Grizzle, and P. Tabuada, *Control Barrier Function Based Quadratic Programs for Safety Critical Systems*, IEEE Transactions on Automatic Control 62(8) (2017), 3861–3876, [doi:10.1109/TAC.2016.2638961](https://doi.org/10.1109/TAC.2016.2638961), robustness of zeroing control barrier functions.
