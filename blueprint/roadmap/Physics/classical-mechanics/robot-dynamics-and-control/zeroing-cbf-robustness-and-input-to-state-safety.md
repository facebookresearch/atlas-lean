# Zeroing CBF robustness and input-to-state safety

When a disturbance enters a CBF-filtered control-affine system through its input channel, an input-to-state safe barrier function keeps an enlarged safe set forward invariant, and the enlargement vanishes as the disturbance bound does.

Let $D \subseteq \mathbb{R}^n$ be open, let $f : D \to \mathbb{R}^n$, $g : D \to \mathbb{R}^{n \times m}$ and $k : D \to \mathbb{R}^m$ be locally Lipschitz, and consider the closed loop with a disturbance in the input channel,

$$
\dot x = f(x) + g(x)\bigl(k(x) + d(t)\bigr), \qquad \|d\|_\infty \le \bar d,
$$

and write $\bar f = f + g k$. Let $h : D \to \mathbb{R}$ be continuously differentiable with $C = \{x : h(x) \ge 0\} \subset D$, let $\alpha$ be an extended class-$\mathcal{K}_\infty$ function and $\iota$ a class-$\mathcal{K}$ function, and suppose that $h$ is an **input-to-state safe barrier function**: for all $x \in D$ and all $\mu \in \mathbb{R}^m$ with $|\mu| \le \bar d$,

$$
L_{\bar f} h(x) + L_g h(x)\,\mu \ge -\alpha(h(x)) - \iota(|\mu|).
$$

Put $\beta(r) = -\alpha(-r)$ and $\gamma = \beta^{-1} \circ \iota$.

**Theorem (Kolathaya–Ames).** For every disturbance with $\|d\|_\infty \le \bar d$, the set $C_d = \{x \in D : h(x) + \gamma(\|d\|_\infty) \ge 0\}$ is forward invariant. In particular, for $\alpha(r) = \lambda r$ with $\lambda > 0$, $C_d = \{x : h(x) + \frac{1}{\lambda}\iota(\|d\|_\infty) \ge 0\}$.

## Expansion

**State-additive disturbances, derived here.** The cited sources do not state this form. For $\dot x = f(x) + g(x)k(x) + d(t)$ with $\|d(t)\|_2 \le \bar d$, a uniformly bounded gradient $\|\nabla h\|_2 \le L_h$, and the nominal condition $L_f h + L_g h\,k \ge -\alpha(h)$, the set $\{x : h(x) \ge \alpha^{-1}(-L_h \bar d)\}$ is forward invariant: the shifted barrier $\tilde h = h + \gamma(\bar d)$ with $\gamma(\bar d) = -\alpha^{-1}(-L_h\bar d)$ satisfies $\dot{\tilde h} \ge -\alpha(h) - L_h \bar d$ by Cauchy–Schwarz, and the CBF comparison argument applies.

## Depends on

- [Control barrier functions keep the safe set forward invariant](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)

## Proof depends on

- [Control barrier functions keep the safe set forward invariant](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)

## Background

- [Input-to-state stability and ISS-Lyapunov characterization](input-to-state-stability-and-iss-lyapunov-characterization.md): stability analogue of input-to-state safety.

## Sources

- S. Kolathaya and A. D. Ames, *Input-to-State Safety With Control Barrier Functions*, IEEE Control Systems Letters 3(1) (2019), 108–113, [doi:10.1109/lcsys.2018.2853698](https://doi.org/10.1109/lcsys.2018.2853698), Definition 4, Theorem 1 and Remark 4, numbering of arXiv:1803.03035v3.
- A. D. Ames, X. Xu, J. W. Grizzle, and P. Tabuada, *Control Barrier Function Based Quadratic Programs for Safety Critical Systems*, IEEE Transactions on Automatic Control 62(8) (2017), 3861–3876, [doi:10.1109/TAC.2016.2638961](https://doi.org/10.1109/TAC.2016.2638961), robustness of zeroing control barrier functions.
