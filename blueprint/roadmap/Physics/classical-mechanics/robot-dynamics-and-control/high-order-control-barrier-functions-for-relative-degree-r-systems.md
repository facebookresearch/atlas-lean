# High-order control barrier functions for relative-degree-r systems

For a safety constraint $h(x) \ge 0$ of relative degree $r \ge 1$ (such as a position constraint with $r = 2$ on a mechanical system), cascading $r$ extended class-$\mathcal{K}$ operators $\psi_k = \dot\psi_{k-1} + \alpha_k(\psi_{k-1})$ defines a High-Order Control Barrier Function whose linear-in-$u$ constraint renders $\bigcap_{k=0}^{r-1} \{\psi_k \ge 0\}$ forward invariant.

Let $D \subseteq \mathbb{R}^n$ be open, let $f : D \to \mathbb{R}^n$ and $g : D \to \mathbb{R}^{n \times m}$ be smooth defining $\dot x = f(x) + g(x) u$, and let $h : D \to \mathbb{R}$ be $C^r$ with **relative degree** $r \ge 1$ on $D$, meaning $L_g L_f^k h(x) = 0$ for all $0 \le k \le r - 2$ and all $x \in D$ (so $u$ first appears linearly in the $r$-th time derivative $h^{(r)}$). Fix strictly increasing extended class-$\mathcal{K}$ functions $\alpha_1, \dots, \alpha_r : \mathbb{R} \to \mathbb{R}$ ($\alpha_i(0) = 0$) with $\alpha_k \in C^{r - k}$ for $1 \le k \le r - 1$ and $\alpha_r$ locally Lipschitz, and recursively define $\psi_0, \dots, \psi_{r-1} : D \to \mathbb{R}$ and sets $C_k = \{x \in D : \psi_{k-1}(x) \ge 0\}$ ($1 \le k \le r$) by

$$
\psi_0(x) = h(x), \qquad \psi_k(x) = L_f \psi_{k-1}(x) + \alpha_k(\psi_{k-1}(x)) \quad (1 \le k \le r - 1),
$$

and the affine-in-$u$ $r$-th order barrier function

$$
\psi_r(x, u) = L_f \psi_{r-1}(x) + L_g \psi_{r-1}(x) u + \alpha_r(\psi_{r-1}(x)).
$$

Call $h$ a **High-Order Control Barrier Function (HOCBF)** of relative degree $r$ if for every $x \in \bigcap_{k=1}^r C_k$ there exists $u \in \mathbb{R}^m$ with $\psi_r(x, u) \ge 0$.

**Theorem (Xiao–Belta, 2022).** If $k : D \to \mathbb{R}^m$ is locally Lipschitz and satisfies $\psi_r(x, k(x)) \ge 0$ for every $x \in D$, then the intersection set $C_{\mathrm{HO}} = \bigcap_{k=1}^r C_k$ is forward invariant under $\dot x = f(x) + g(x) k(x)$: every solution with $x(0) \in C_{\mathrm{HO}}$ satisfies $h(x(t)) = \psi_0(x(t)) \ge 0$ on its entire interval of existence.

**Proof.** First, forward induction on $k = 0, \dots, r - 2$ shows that $\psi_k$ is a smooth composition of $h, L_f h, \dots, L_f^k h$, so by the chain rule and $L_g L_f^j h \equiv 0$ ($j \le r - 2$) we have $L_g \psi_k \equiv 0$ for every $0 \le k \le r - 2$. Now proceed by backward induction on $j = r - 1, \dots, 0$. At $j = r - 1$,

$$
\frac{d}{dt}\psi_{r-1}(x(t)) = L_f \psi_{r-1}(x) + L_g \psi_{r-1}(x) k(x) \ge -\alpha_r(\psi_{r-1}(x))
$$

with $\psi_{r-1}(x(0)) \ge 0$, so the first-order CBF invariance theorem implies $\psi_{r-1}(x(t)) \ge 0$ on the maximal interval of existence. Inductively, once $\psi_j(x(t)) \ge 0$ holds for all $t$, since $L_g \psi_{j-1} \equiv 0$ we have

$$
\psi_j(x(t)) = \frac{d}{dt}\psi_{j-1}(x(t)) + \alpha_j(\psi_{j-1}(x(t))) \ge 0,
$$

which yields $\frac{d}{dt}\psi_{j-1}(x(t)) \ge -\alpha_j(\psi_{j-1}(x(t)))$ with $\psi_{j-1}(x(0)) \ge 0$, so comparison again implies $\psi_{j-1}(x(t)) \ge 0$. Reaching $j = 0$ gives $h(x(t)) = \psi_0(x(t)) \ge 0$.

## Depends on

- [Control barrier functions keep the safe set forward invariant](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)

## Proof depends on

- [Control barrier functions keep the safe set forward invariant](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)

## Sources

- W. Xiao and C. Belta, *High-Order Control Barrier Functions*, IEEE Transactions on Automatic Control 67(7) (2022), 3655–3662, [doi:10.1109/tac.2021.3105491](https://doi.org/10.1109/tac.2021.3105491), High-Order Control Barrier Functions and forward invariance.
