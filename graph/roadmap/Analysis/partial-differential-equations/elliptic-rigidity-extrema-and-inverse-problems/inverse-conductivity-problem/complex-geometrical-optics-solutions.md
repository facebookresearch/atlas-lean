# Existence and asymptotics of Sylvester–Uhlmann CGO solutions

For any compactly supported bounded potential $q \in L^\infty(\mathbb{R}^d)$ ($d \ge 2$) and sufficiently large null frequency $\zeta \in \mathbb{C}^d$ ($\zeta \cdot \zeta = 0$), $(-\Delta + q) v = 0$ admits a unique Complex Geometrical Optics (CGO) solution $v(x, \zeta) = e^{x \cdot \zeta}(1 + \psi(x, \zeta))$ with $\|\psi(\cdot, \zeta)\|_{L^2_\delta} = O(|\zeta|^{-1})$.

**Theorem (Sylvester–Uhlmann, 1987).** Let $d \ge 2$, let $-1 < \delta < 0$, and let $q \in L^\infty(\mathbb{R}^d)$ have compact support contained in a ball $B(0, R)$ ($R > 0$). There exist constants $M_0 > 0$ and $C > 0$ (depending only on $d, \delta, R$) such that for every $\zeta \in \mathbb{C}^d$ with $\zeta \cdot \zeta = 0$ and $|\zeta| \ge M_0 (1 + \|q\|_{L^\infty(\mathbb{R}^d)})$, there is a unique solution $v(\cdot, \zeta) \in H^1_{\mathrm{loc}}(\mathbb{R}^d)$ of $(-\Delta + q) v = 0$ of the form

$$
v(x, \zeta) = e^{x \cdot \zeta}\bigl(1 + \psi(x, \zeta)\bigr), \qquad \psi(\cdot, \zeta) \in L^2_\delta(\mathbb{R}^d),
$$

and the remainder satisfies the asymptotic decay estimate

$$
\|\psi(\cdot, \zeta)\|_{L^2_\delta(\mathbb{R}^d)} \le \frac{C}{|\zeta|}\, \|q\|_{L^\infty(\mathbb{R}^d)}.
$$

**Proof.** Substituting $v = e^{x \cdot \zeta}(1 + \psi)$ into $(-\Delta + q) v = 0$ yields the conjugated equation $L_\zeta \psi = -q(1 + \psi)$, which in $L^2_\delta(\mathbb{R}^d)$ is equivalent to the Lippmann–Schwinger integral equation $(I + G_\zeta M_q) \psi = -G_\zeta q$, where $M_q$ denotes multiplication by $q$. Because $\operatorname{supp}(q) \subseteq B(0, R)$, $M_q : L^2_\delta(\mathbb{R}^d) \to L^2_{\delta+1}(\mathbb{R}^d)$ is bounded with norm at most $(1 + R^2)^{1/2} \|q\|_{L^\infty}$. By the Sylvester–Uhlmann weighted resolvent estimate, $\|G_\zeta M_q\|_{L^2_\delta \to L^2_\delta} \le C(d, \delta)(1 + R^2)^{1/2} \|q\|_{L^\infty} / |\zeta| \le 1/2$ for $|\zeta|$ sufficiently large, so Neumann series inversion yields a unique $\psi \in L^2_\delta(\mathbb{R}^d)$ with $\|\psi\|_{L^2_\delta} \le 2 \|G_\zeta q\|_{L^2_\delta} \le C' |\zeta|^{-1} \|q\|_{L^\infty}$.

## Depends on

- [Sylvester–Uhlmann weighted $L^2$ resolvent estimate](sylvester-uhlmann-weighted-resolvent-estimate.md)

## Proof depends on

- [Sylvester–Uhlmann weighted $L^2$ resolvent estimate](sylvester-uhlmann-weighted-resolvent-estimate.md)

## Sources

- J. Sylvester and G. Uhlmann, [*A global uniqueness theorem for an inverse boundary value problem*](https://doi.org/10.2307/1971291), Ann. of Math. 125(1) (1987), 153–169: Section 1, Theorem 1.1 and Section 3.
- G. Uhlmann, [*Electrical impedance tomography and Calderón's problem*](https://doi.org/10.1088/0266-5611/25/12/123011), Inverse Problems 25(12) (2009), 123011: Section 3.1, Theorem 3.1.
