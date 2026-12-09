# Geometric stripe-to-spot transition on rectangular domains

On a two-dimensional rectangle $[0, L_x] \times [0, L_y]$ with homogeneous Neumann boundary conditions and Turing band $(k_-^2, k_+^2)$, every unstable mode is strictly one-dimensional (stripes across the narrow axis) whenever $L_y \le \pi / k_+$, whereas two-dimensional spotted modes ($n, m \ge 1$) require $L_x^{-2} + L_y^{-2} < k_+^2 / \pi^2$.

**Setting.** Consider the linearized Turing operator on the rectangle $[0, L_x] \times [0, L_y]$ ($L_x, L_y > 0$) with homogeneous Neumann boundary conditions, whose eigenfunctions $\cos(n\pi x / L_x) \cos(m\pi y / L_y)$ ($n, m \in \mathbb{N}$) have squared wavenumbers

$$k_{n,m}^2 = \pi^2 \left(\frac{n^2}{L_x^2} + \frac{m^2}{L_y^2}\right),$$

and open Turing instability band $(k_-^2, k_+^2)$ with $0 < k_- < k_+$.

**Theorem (Murray geometric stripe-versus-spot constraint).**

1. **Narrow-domain stripe exclusion of spots:** If $L_y \le \pi / k_+$, then every pair $(n, m) \in \mathbb{N}^2$ with $m \ge 1$ satisfies $k_{n,m}^2 \ge \pi^2 / L_y^2 \ge k_+^2$, lying outside $(k_-^2, k_+^2)$. Hence every unstable mode has $m = 0$ (transversely uniform stripes $\cos(n\pi x / L_x)$).
2. **Threshold for genuinely two-dimensional modes:** An unstable two-dimensional mode with both $n \ge 1$ and $m \ge 1$ can exist only if the fundamental mixed mode $(1, 1)$ lies below $k_+^2$, namely

$$\frac{1}{L_x^2} + \frac{1}{L_y^2} < \frac{k_+^2}{\pi^2}.$$

This geometric constraint explains Murray's animal coat-marking rule: a tapered appendage (such as a tail) can transition from two-dimensional spots on the wider body to one-dimensional stripes where its circumference falls below the spot threshold, but not conversely in a single uniform Turing mechanism.

## Depends on

- [Critical domain size and unstable Neumann mode count](critical-domain-size-for-turing-mode-selection.md)
- [Turing instability](../../turing-patterns-and-diffusion-driven-instability/turing-instability.md)

## Proof depends on

- [Critical domain size and unstable Neumann mode count](critical-domain-size-for-turing-mode-selection.md)

## Sources

- J. D. Murray, "A Pre-pattern formation mechanism for animal coat markings", *Journal of Theoretical Biology* 88(1) (1981), 161–199, Secs. 3–4. <https://doi.org/10.1016/0022-5193(81)90334-9>
- J. D. Murray, *Mathematical Biology II: Spatial Models and Biomedical Applications*, 3rd ed., Springer (2003), Ch. 3, §3.2. <https://doi.org/10.1007/b98869>
