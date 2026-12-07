# Wavefront obstruction for the self-product $\delta_0 \cdot \delta_0$

Because the Dirac delta $\delta_0$ on $\mathbb{R}$ carries both positive and negative covectors in $\mathrm{WF}(\delta_0) = \{(0, \xi) : \xi \neq 0\}$, its wavefront self-sum contains $(0, 0)$, violating Hörmander's criterion and obstructing a canonical distributional square $\delta_0^2$.

**Failure of Hörmander's criterion.** For every $\xi \neq 0$, both $(0, \xi)$ and $(0, -\xi)$ lie in $\mathrm{WF}(\delta_0)$, so

$$
(0, \xi) + (0, -\xi) = (0, 0) \in (\mathrm{WF}(\delta_0) + \mathrm{WF}(\delta_0)) \cap (\mathbb{R} \times \{0\}).
$$

On the Fourier side, $\widehat{\delta_0}(\xi) = 1$, so the convolution $\frac{1}{2\pi} \int_{\mathbb{R}} 1 \cdot 1\,d\eta$ diverges identically.

**Divergence of smooth mollifier squares.** Let $\rho \in C_c^\infty(\mathbb{R}; \mathbb{R})$ be any smooth mollifier with $\int_{\mathbb{R}} \rho(y)\,dy = 1$ (hence $\|\rho\|_{L^2}^2 = \int_{\mathbb{R}} \rho(y)^2\,dy > 0$), and set $\rho_\varepsilon(x) = \varepsilon^{-1} \rho(x / \varepsilon)$ for $\varepsilon > 0$. Although $\rho_\varepsilon \to \delta_0$ in $\mathcal{D}'(\mathbb{R})$, for every $\varphi \in C_c^\infty(\mathbb{R})$ the change of variable $x = \varepsilon y$ yields

$$
\int_{\mathbb{R}} \rho_\varepsilon(x)^2 \varphi(x)\,dx = \frac{1}{\varepsilon} \int_{\mathbb{R}} \rho(y)^2 \varphi(\varepsilon y)\,dy = \frac{\|\rho\|_{L^2}^2 \varphi(0)}{\varepsilon} + O(1)
$$

as $\varepsilon \to 0^+$, which diverges whenever $\varphi(0) \neq 0$. Thus $(\rho_\varepsilon)^2$ admits no distributional limit in $\mathcal{D}'(\mathbb{R})$.

## Depends on

- [Singular support and wavefront set of the Dirac delta on $\mathbb{R}$](wavefront-set-of-dirac-delta.md)
- [Hörmander's wavefront multiplication criterion](../wavefront-sets/hormander-wavefront-multiplication-criterion.md)

## Proof depends on

- [Singular support and wavefront set of the Dirac delta on $\mathbb{R}$](wavefront-set-of-dirac-delta.md)
- [Hörmander's wavefront multiplication criterion](../wavefront-sets/hormander-wavefront-multiplication-criterion.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Section 8.2 (Theorem 8.2.10), [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
- Laurent Schwartz, "Sur l'impossibilité de la multiplication des distributions", *C. R. Acad. Sci. Paris* **239** (1954), 847–848.
