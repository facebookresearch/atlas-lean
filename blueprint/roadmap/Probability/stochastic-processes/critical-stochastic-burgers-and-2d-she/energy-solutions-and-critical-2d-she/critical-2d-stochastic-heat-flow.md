# Caravenna–Sun–Zygouras Critical 2D Stochastic Heat Flow

In the critical window $\beta_N^2 = \frac{\pi}{\log N}\bigl(1 + \frac{\vartheta + o(1)}{\log N}\bigr)$ ($\vartheta \in \mathbb{R}$), the rescaled partition functions of 2D directed polymers in random environment converge to a universal non-Gaussian measure-valued flow $\mathscr{Z}^\vartheta_{s, t}(dx, dy)$, the Critical 2D Stochastic Heat Flow.

Consider the $(2 + 1)$-dimensional directed polymer partition function $Z^{\beta_N}_{N s, N t}(x, y)$ in an i.i.d. disorder environment with finite exponential moments, tuned inside the **critical window**

$$
\beta_N^2 = \frac{\pi}{\log N}\left(1 + \frac{\vartheta + o(1)}{\log N}\right), \qquad \vartheta \in \mathbb{R},
$$

and define the diffusively rescaled random measure $\mathcal{Z}^{(N)}_{s, t}(dx, dy)$ on $\mathbb{R}^2 \times \mathbb{R}^2$ (for $0 \le s < t$) by integrating $Z^{\beta_N}_{Ns, Nt}(\sqrt{N} x, \sqrt{N} y)$ at scale $\sqrt{N}$. Let $g_t(z) := \frac{1}{2\pi t}\exp(-|z|^2/(2t))$ ($t > 0$, $z \in \mathbb{R}^2$) denote the standard 2D heat kernel.

**Theorem (Caravenna–Sun–Zygouras Critical 2D Stochastic Heat Flow).** For every $\vartheta \in \mathbb{R}$:

1. *(Existence and universality of the polymer scaling limit, Theorem 1.1.)* As $N \to \infty$, the finite-dimensional distributions of $\bigl(\mathcal{Z}^{(N)}_{s, t}(dx, dy)\bigr)_{0 \le s < t}$ converge in law (in the vague topology on positive Radon measures on $\mathbb{R}^2 \times \mathbb{R}^2$) to a universal, non-trivial, non-Gaussian limit flow $\mathscr{Z}^\vartheta = \bigl(\mathscr{Z}^\vartheta_{s, t}(dx, dy)\bigr)_{0 \le s < t}$, independent of the microscopic disorder law (and the canonical candidate continuum limit of the critical 2D SHE).
2. *(Invariances and first two moments, Theorem 1.2.)* The flow $\mathscr{Z}^\vartheta$ is translation-invariant in space and time, satisfies the diffusive scaling covariance $\mathscr{Z}^\vartheta_{a s, a t}(\sqrt{a}\,dx, \sqrt{a}\,dy) \stackrel{d}{=} a\, \mathscr{Z}^{\vartheta + \log a}_{s, t}(dx, dy)$ for every $a > 0$, has mean $\mathbb{E}[\mathscr{Z}^\vartheta_{s, t}(dx, dy)] = \frac{1}{2} g_{\frac{1}{2}(t - s)}(y - x)\,dx\,dy$, and has explicit covariance kernel $K^\vartheta_{t - s}$ governed by the two-dimensional Dickman / renewal operator.

## Depends on

- [Mollified 2D stochastic heat equation and critical logarithmic coupling phase transition](mollified-2d-stochastic-heat-equation-and-critical-coupling.md)
- [Subcritical 2D SHE and Edwards–Wilkinson Gaussian fluctuations](subcritical-2d-she-edwards-wilkinson-limit.md)

## Proof depends on

- [Mollified 2D stochastic heat equation and critical logarithmic coupling phase transition](mollified-2d-stochastic-heat-equation-and-critical-coupling.md)
- [Subcritical 2D SHE and Edwards–Wilkinson Gaussian fluctuations](subcritical-2d-she-edwards-wilkinson-limit.md)

## Expansion

Decompose the construction and uniqueness of the Critical 2D Stochastic Heat Flow into four milestones:
1. **Critical renewal and Dickman-function moment estimates:** establish sharp $L^2$ and $L^3$ moment asymptotics and uniform integrability of polymer partition functions in the critical window $\beta_N^2 = \frac{\pi}{\log N}(1 + \frac{\vartheta + o(1)}{\log N})$ (CSZ 2019, Section 2; CSZ 2023, Section 3).
2. **Coarse-graining and Lindeberg replacement:** divide space-time into mesoscopic blocks of scale $\varepsilon N$ and prove that replacing microscopic disorder by a coarse-grained model changes finite-dimensional distributions by $o(1)$ (CSZ 2023, Sections 4–6).
3. **Uniqueness of the limit law via multi-scale coarse-graining:** show that any two subsequential limits of $(\mathcal{Z}^{(N)}_{s, t})$ agree in distribution by matching coarse-grained functional integrals, establishing Theorem 1.1 (Sections 7–8).
4. **Symmetries and covariance kernel $K^\vartheta$:** deduce translation invariance, scaling covariance $\vartheta \mapsto \vartheta + \log a$, exact mean $\frac{1}{2} g_{\frac{1}{2}(t-s)}(y-x)\,dx\,dy$, and the explicit two-point kernel $K^\vartheta$ of Theorem 1.2 (Section 2).

## Sources

- F. Caravenna, R. Sun, and N. Zygouras, *The critical 2d Stochastic Heat Flow*, Invent. Math. 233 (2023), 325–460, Theorem 1.1 and Theorem 1.2, [Springer](https://doi.org/10.1007/s00222-023-01184-7).
