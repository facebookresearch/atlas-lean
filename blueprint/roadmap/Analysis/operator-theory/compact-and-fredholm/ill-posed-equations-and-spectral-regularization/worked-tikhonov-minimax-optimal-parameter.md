# Minimax-optimal parameter choice for 1D second integration

Optimizing the Tikhonov error bound $\frac{\delta}{2\sqrt{\alpha}} + \frac{\sqrt{\alpha}\, E}{2}$ over $\alpha > 0$ uniquely selects $\alpha^*(\delta) = \delta / E$ and yields the minimax-optimal error $\|x_{\alpha^*(\delta)}^\delta - x^\dagger\| \le \sqrt{\delta E}$ on $\mathcal{X}_{1/2, E}$.

**Theorem (Worked capstone optimization and minimax optimality).** Let $T : L^2(0, \pi) \to L^2(0, \pi)$ be the [1D Dirichlet second-integration operator](second-integration-compact-operator-svd.md) ($\sigma_k = k^{-2}$), let $E > 0$ and $\delta > 0$, and let $\mathcal{X}_{1/2, E} = \{T w : \|w\|_{L^2} \le E\}$.

1. **Exact parameter optimization:** The function $f(\alpha) := \frac{\delta}{2\sqrt{\alpha}} + \frac{\sqrt{\alpha}\, E}{2}$ on $(0, \infty)$ attains its unique global minimum at

$$
\alpha^*(\delta) = \frac{\delta}{E},
$$

with minimum value $f(\alpha^*(\delta)) = \sqrt{\delta E}$. Consequently, for every $x^\dagger \in \mathcal{X}_{1/2, E}$ and every $y^\delta$ with $\|y^\delta - T x^\dagger\|_{L^2} \le \delta$,

$$
\|x_{\alpha^*(\delta)}^\delta - x^\dagger\|_{L^2} \le \sqrt{\delta E}.
$$

2. **Minimax optimality:** Define $\omega(\delta, \mathcal{X}_{1/2, E}) := \sup\{\|x\|_{L^2} : x \in \mathcal{X}_{1/2, E},\ \|T x\|_{L^2} \le \delta\}$. For every $0 < \delta \le E$,

$$
\frac{1}{4}\sqrt{\delta E} \le \omega(\delta, \mathcal{X}_{1/2, E}) \le \sqrt{\delta E},
$$

with exact equality $\omega(\delta_m, \mathcal{X}_{1/2, E}) = \sqrt{\delta_m E}$ whenever $\delta_m = m^{-4} E$ ($m \in \mathbb{N}_{\ge 1}$), and every reconstruction map $R : L^2(0, \pi) \to L^2(0, \pi)$ (linear or nonlinear) satisfies $\sup_{x \in \mathcal{X}_{1/2, E}} \sup_{\|y^\delta - T x\| \le \delta} \|R(y^\delta) - x\|_{L^2} \ge \omega(\delta, \mathcal{X}_{1/2, E})$.

**Proof.** By the AM–GM inequality, $\frac{\delta}{2\sqrt{\alpha}} + \frac{\sqrt{\alpha}\, E}{2} \ge 2\sqrt{\frac{\delta}{2\sqrt{\alpha}} \cdot \frac{\sqrt{\alpha}\, E}{2}} = \sqrt{\delta E}$, with equality if and only if $\frac{\delta}{2\sqrt{\alpha}} = \frac{\sqrt{\alpha}\, E}{2}$, i.e., $\alpha = \delta / E$; combining with the sharp filter error bound yields (1). For (2), Cauchy–Schwarz gives $\|x\|_{L^2}^2 = \langle T w, x \rangle = \langle w, T x \rangle \le E \delta$, so $\omega(\delta, \mathcal{X}_{1/2, E}) \le \sqrt{\delta E}$. For the lower bound, given $0 < \delta \le E$, set $m := \lceil (E/\delta)^{1/4} \rceil \ge 1$ and $w := E e_m$, so $x := T w = m^{-2} E e_m \in \mathcal{X}_{1/2, E}$. Then $\|T x\|_{L^2} = m^{-4} E \le \delta$, while $m \le 2 (E/\delta)^{1/4}$ gives $\|x\|_{L^2} = m^{-2} E \ge \frac{1}{4}\sqrt{\delta E}$ (with equality $\|x\|_{L^2} = \sqrt{\delta_m E}$ when $\delta = m^{-4} E$). Because $\pm x \in \mathcal{X}_{1/2, E}$ both satisfy $\|0 - T(\pm x)\|_{L^2} \le \delta$, the triangle inequality gives $\max(\|R(0) - x\|_{L^2}, \|R(0) + x\|_{L^2}) \ge \|x\|_{L^2}$, proving the minimax lower bound.

## Depends on

- [Sharp Tikhonov filter bound for 1D second integration under a source condition](worked-tikhonov-second-integration-error-bound.md)

## Proof depends on

- [Sharp Tikhonov filter bound for 1D second integration under a source condition](worked-tikhonov-second-integration-error-bound.md)

## Sources

- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Section 3.2 and Section 5.1.
