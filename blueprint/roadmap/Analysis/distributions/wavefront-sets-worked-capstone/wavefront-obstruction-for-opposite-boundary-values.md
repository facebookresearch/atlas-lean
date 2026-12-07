# Wavefront obstruction for the product $u_+ \cdot u_-$

Removing the same-cone hypothesis by pairing $u_+ = (x + i0)^{-1}$ with $u_- = (x - i0)^{-1}$ causes $\mathrm{WF}(u_+) + \mathrm{WF}(u_-)$ to intersect the zero section at $(0, 0)$, violating Hörmander's criterion and obstructing a canonical distributional product.

**Failure of Hörmander's criterion.** For every $\xi > 0$, $(0, \xi) \in \mathrm{WF}(u_+)$ and $(0, -\xi) \in \mathrm{WF}(u_-)$, so

$$
(0, \xi) + (0, -\xi) = (0, 0) \in (\mathrm{WF}(u_+) + \mathrm{WF}(u_-)) \cap (\mathbb{R} \times \{0\}).
$$

Correspondingly, the formal Fourier convolution diverges for every $\xi \in \mathbb{R}$:

$$
\frac{1}{2\pi} \int_{\mathbb{R}} \widehat{u_+}(\eta) \widehat{u_-}(\xi - \eta)\,d\eta = 2\pi \int_{\max(0, \xi)}^\infty d\eta = +\infty.
$$

**Divergence of boundary-value regularizations.** For any $\varepsilon, \delta > 0$, partial fractions give the exact identity

$$
u_{+,\varepsilon}(x) u_{-,\delta}(x) = \frac{1}{(x + i\varepsilon)(x - i\delta)} = \frac{1}{i(\varepsilon + \delta)} \left( u_{-,\delta}(x) - u_{+,\varepsilon}(x) \right).
$$

Setting $\delta = \varepsilon > 0$, for every real test function $\varphi \in C_c^\infty(\mathbb{R})$ with $\varphi(0) > 0$ (and $\varphi \ge 0$ near $0$), the substitution $x = \varepsilon y$ gives

$$
\int_{\mathbb{R}} u_{+,\varepsilon}(x) u_{-,\varepsilon}(x) \varphi(x)\,dx = \int_{\mathbb{R}} \frac{\varphi(x)}{x^2 + \varepsilon^2}\,dx = \frac{\pi \varphi(0)}{\varepsilon} + O(1) \longrightarrow +\infty
$$

as $\varepsilon \to 0^+$. Thus $u_{+,\varepsilon} u_{-,\varepsilon}$ has no limit in $\mathcal{D}'(\mathbb{R})$, demonstrating that Hörmander's zero-section exclusion cannot be dropped.

## Depends on

- [Singular support and one-sided wavefront set of $u_+ = (x + i0)^{-1}$](wavefront-set-of-upper-half-plane-boundary-value.md)
- [Singular support and one-sided wavefront set of $u_- = (x - i0)^{-1}$](wavefront-set-of-lower-half-plane-boundary-value.md)
- [Hörmander's wavefront multiplication criterion](../wavefront-sets/hormander-wavefront-multiplication-criterion.md)

## Proof depends on

- [Singular support and one-sided wavefront set of $u_+ = (x + i0)^{-1}$](wavefront-set-of-upper-half-plane-boundary-value.md)
- [Singular support and one-sided wavefront set of $u_- = (x - i0)^{-1}$](wavefront-set-of-lower-half-plane-boundary-value.md)
- [Sokhotski–Plemelj identity and Fourier transforms of $(x \pm i0)^{-1}$](sokhotski-plemelj-identity-and-fourier-transform.md)
- [The pairing with $(x + i\varepsilon)^{-1}$](../sokhotski-plemelj-formula/u-plus-eps.md)
- [The pairing with $(x - i\varepsilon)^{-1}$](../sokhotski-plemelj-formula/u-minus-eps.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Section 8.2 (Theorem 8.2.10) and Section 3.1, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
