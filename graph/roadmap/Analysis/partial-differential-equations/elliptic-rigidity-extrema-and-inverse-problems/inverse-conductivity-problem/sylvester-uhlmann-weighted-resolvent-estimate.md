# Sylvester–Uhlmann weighted $L^2$ resolvent estimate

For $-1 < \delta < 0$ and large null frequencies $\zeta \in \mathbb{C}^d$ ($\zeta \cdot \zeta = 0$), Faddeev's operator $G_\zeta = (-\Delta - 2\zeta \cdot \nabla)^{-1}$ maps $L^2_{\delta+1}(\mathbb{R}^d)$ boundedly into $L^2_\delta(\mathbb{R}^d)$ with norm decaying as $O(|\zeta|^{-1})$.

**Theorem (Sylvester–Uhlmann, 1987).** Let $d \ge 2$ and fix $-1 < \delta < 0$. There exists a constant $C = C(d, \delta) < \infty$ such that for every $\zeta \in \mathbb{C}^d$ satisfying $\zeta \cdot \zeta = 0$ and $|\zeta| \ge 1$, the [Faddeev inverse operator](weighted-l-2-delta-spaces.md) $G_\zeta$ extends to a unique bounded linear operator $G_\zeta : L^2_{\delta+1}(\mathbb{R}^d) \to L^2_\delta(\mathbb{R}^d)$ satisfying $L_\zeta(G_\zeta f) = f$ in $\mathcal{S}'(\mathbb{R}^d)$ and

$$
\|G_\zeta f\|_{L^2_\delta(\mathbb{R}^d)} \le \frac{C(d, \delta)}{|\zeta|}\, \|f\|_{L^2_{\delta+1}(\mathbb{R}^d)} \qquad \bigl(f \in L^2_{\delta+1}(\mathbb{R}^d)\bigr).
$$

**Proof sketch.** By rotation and scaling invariance of the Laplacian and the weight equivalence $(1 + |x|^2)^\delta$, reduce to $\zeta = s(e_1 + i e_2)$ with $s = |\zeta|/\sqrt{2} \ge 1/\sqrt{2}$. Split the Fourier domain into a neighborhood of the characteristic set $p_\zeta(\xi) = 0$ (where the gradient of $p_\zeta$ has size $\asymp s$) and its complement. Away from the zero set, $|p_\zeta(\xi)|^{-1} \lesssim s^{-1}$ gives the bound directly by Plancherel; near the zero set, flattening the smooth characteristic manifold and applying the one-dimensional weighted Hilbert-transform/Cauchy-type estimate in $L^2_{\delta+1} \to L^2_\delta$ for $-1 < \delta < 0$ yields the $O(s^{-1})$ decay.

## Depends on

- [Weighted $L^2_\delta$ spaces](weighted-l-2-delta-spaces.md)
- [Conjugated Laplacian for a null frequency](conjugated-laplacian-for-a-null-frequency.md)
- [Characteristic set of the conjugated Laplacian](characteristic-set-of-the-conjugated-laplacian.md)
- [Inverse Faddeev symbol is locally integrable](inverse-faddeev-symbol-is-locally-integrable.md)
- [Faddeev inverse operator](faddeev-inverse-operator.md)

## Proof depends on

- [Weighted $L^2_\delta$ spaces](weighted-l-2-delta-spaces.md)
- [Conjugated Laplacian for a null frequency](conjugated-laplacian-for-a-null-frequency.md)
- [Characteristic set of the conjugated Laplacian](characteristic-set-of-the-conjugated-laplacian.md)
- [Inverse Faddeev symbol is locally integrable](inverse-faddeev-symbol-is-locally-integrable.md)
- [Faddeev inverse operator](faddeev-inverse-operator.md)

## Sources

- J. Sylvester and G. Uhlmann, [*A global uniqueness theorem for an inverse boundary value problem*](https://doi.org/10.2307/1971291), Ann. of Math. 125(1) (1987), 153–169: Section 2, Proposition 2.1 and Theorem 2.2 (pp. 158–164).
