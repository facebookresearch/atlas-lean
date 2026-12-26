# Two-phase Stefan freezing with convective or Dirichlet boundary cooling

Whereas [Neumann similarity solution of the one-phase Stefan problem](../../../Analysis/partial-differential-equations/one-phase-stefan-problem/neumann-similarity-solution-of-the-one-phase-stefan-problem.md)
models melting of an initially isothermal solid under a prescribed boundary temperature, cooling a semi-infinite liquid at an initial
temperature above its freezing point $T_f$ couples conduction in both phases across the moving solidification front and, under a $t^{-1/2}$
convective law, produces a sharp cooling-coefficient threshold separating instantaneous freezing from pure liquid cooling.

**Theorem (Tarzia).** Fix constant phase properties with common mass density $\rho > 0$, thermal conductivities $k_s, k_\ell > 0$, specific
heats $c_s, c_\ell > 0$, thermal diffusivities $\alpha_s = k_s/(\rho c_s) > 0$ and $\alpha_\ell = k_\ell/(\rho c_\ell) > 0$, latent heat
of fusion per unit mass $\ell > 0$, freezing temperature $T_f$, initial uniform liquid temperature $T_i > T_f$, and external temperature
$T_\infty < T_f$ (or wall temperature $T_0 < T_f$). For $t > 0$ and $x > 0$, consider the one-dimensional two-phase freezing problems:

- **Fixed-temperature problem $\mathrm{(P1)}$:** a free boundary $s(t) > 0$ with $s(0) = 0$ separates solid ($0 < x < s(t)$) and liquid
  ($x > s(t)$) satisfying $\partial_t T_s = \alpha_s \partial_{xx} T_s$, $\partial_t T_\ell = \alpha_\ell \partial_{xx} T_\ell$,
  $T_\ell(x, 0) = \lim_{x \to \infty} T_\ell(x, t) = T_i$, fixed-face condition $T_s(0, t) = T_0 < T_f$, and interface conditions
  $T_s(s(t), t) = T_\ell(s(t), t) = T_f$ and $k_s \partial_x T_s(s(t), t) - k_\ell \partial_x T_\ell(s(t), t) = \rho\ell\, s'(t)$.
- **Convective-boundary problem $\mathrm{(P2)}$:** identical PDE, initial, far-field, and interface equations, with $T_s(0, t) = T_0$
  replaced by the convective condition $k_s \partial_x T_s(0, t) = h_0 t^{-1/2}\big(T_s(0, t) - T_\infty\big)$ for $h_0 > 0$.

Define the critical convective coefficient and the ratio $\beta := \sqrt{\alpha_\ell / \alpha_s} > 0$ by

$$
h_{\mathrm{crit}} := \frac{k_\ell(T_i - T_f)}{\sqrt{\pi\alpha_\ell}\,(T_f - T_\infty)}.
$$

Then:

1. **Convective freezing threshold.** Problem $\mathrm{(P2)}$ admits a classical similarity two-phase freezing solution with free boundary
   $s(t) = 2\lambda\sqrt{\alpha_\ell t}$ ($\lambda > 0$) if and only if $h_0 > h_{\mathrm{crit}}$. In that supercritical regime, $\lambda$ is
   the unique positive root of $F(\lambda) = \lambda$, where

    $$
    F(x) := \frac{h_0(T_f - T_\infty)}{\rho\ell\sqrt{\alpha_\ell}}\frac{\exp(-\beta^2 x^2)}{1 + \frac{h_0\sqrt{\pi\alpha_s}}{k_s}\operatorname{erf}(\beta x)} - \frac{c_\ell(T_i - T_f)}{\ell\sqrt{\pi}}\frac{\exp(-x^2)}{\operatorname{erfc}(x)},
    $$

    and the solid and liquid temperature profiles are

    $$
    T_s(x, t) = T_\infty + \frac{T_f - T_\infty}{\operatorname{erf}(\beta\lambda) + \frac{k_s}{h_0\sqrt{\pi\alpha_s}}}\left[\frac{k_s}{h_0\sqrt{\pi\alpha_s}} + \operatorname{erf}\!\left(\frac{x}{2\sqrt{\alpha_s t}}\right)\right], \qquad T_\ell(x, t) = T_i - \frac{T_i - T_f}{\operatorname{erfc}(\lambda)}\operatorname{erfc}\!\left(\frac{x}{2\sqrt{\alpha_\ell t}}\right).
    $$

2. **Subcritical pure liquid cooling.** If $0 < h_0 \le h_{\mathrm{crit}}$, no solidification occurs: the domain $x > 0$ remains liquid,
   solving $\partial_t T_\ell = \alpha_\ell\partial_{xx} T_\ell$ with $T_\ell(x, 0) = T_i$ and
   $k_\ell \partial_x T_\ell(0, t) = h_0 t^{-1/2}\big(T_\ell(0, t) - T_\infty\big)$, with explicit solution

    $$
    T_\ell(x, t) = T_i - \frac{h_0\sqrt{\pi\alpha_\ell}}{k_\ell + h_0\sqrt{\pi\alpha_\ell}}(T_i - T_\infty)\operatorname{erfc}\!\left(\frac{x}{2\sqrt{\alpha_\ell t}}\right),
    $$

    whose wall temperature $T_\ell(0, t) = (k_\ell T_i + h_0\sqrt{\pi\alpha_\ell}\,T_\infty)/(k_\ell + h_0\sqrt{\pi\alpha_\ell})$ satisfies
    $T_\ell(0, t) \ge T_f$ for all $t > 0$.

3. **Equivalence with the fixed-temperature Neumann problem.** When $h_0 > h_{\mathrm{crit}}$, the convective solution $(s, T_s, T_\ell)$ of
   $\mathrm{(P2)}$ coincides identically with the solution of $\mathrm{(P1)}$ for wall temperature

    $$
    T_0 = T_\infty + \frac{(T_f - T_\infty)\,k_s}{k_s + h_0\sqrt{\pi\alpha_s}\operatorname{erf}(\beta\lambda)} \in (T_\infty, T_f).
    $$

    Conversely, given any $T_0 < T_f$ and the similarity coefficient $\xi > 0$ of $\mathrm{(P1)}$ solving $G(\xi) = \xi$, where

    $$
    G(x) := \frac{c_s(T_f - T_0)}{\ell\sqrt{\pi}\beta}\frac{\exp(-\beta^2 x^2)}{\operatorname{erf}(\beta x)} - \frac{c_\ell(T_i - T_f)}{\ell\sqrt{\pi}}\frac{\exp(-x^2)}{\operatorname{erfc}(x)},
    $$

    for every ambient temperature $T_\infty < T_0$ setting

    $$
    h_0 = \frac{k_s(T_f - T_0)}{\sqrt{\pi\alpha_s}\,(T_0 - T_\infty)\operatorname{erf}(\beta\xi)}
    $$

    automatically satisfies $h_0 > h_{\mathrm{crit}}$ and yields the identical free boundary ($\lambda = \xi$) and temperature fields in
    $\mathrm{(P2)}$.

4. **Interface coefficient bound.** Consequently, for $\mathrm{(P1)}$ with $T_0 < T_f < T_i$,
   $\operatorname{erf}(\beta\xi) < \frac{k_s}{k_\ell}\beta\,\frac{T_f - T_0}{T_i - T_f}$.

## Depends on

- [Heat equation](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/README.md)
- [Complementary error function](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc.md)
- [Convective heat rate](../../../Physics/thermodynamics-and-heat-transfer/range-guarded-empirical-heat-transfer-correlatio/convective-heat-rate.md)

## Proof depends on

- [Heat equation](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/README.md)
- [Derivative of the complementary error function](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-deriv.md)
- [The complementary error function is strictly decreasing](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-strict-anti.md)
- [The complementary error function at zero](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-zero.md)
- [The complementary error function vanishes at infinity](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-tendsto-at-top.md)
- [The error-function profile solves the diffusion equation](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-profile-pde.md)
- [Convective heat rate](../../../Physics/thermodynamics-and-heat-transfer/range-guarded-empirical-heat-transfer-correlatio/convective-heat-rate.md)

## Sources

- D. A. Tarzia, [*Relationship between Neumann solutions for two-phase Lamé–Clapeyron–Stefan problems with convective and temperature boundary conditions*](https://doi.org/10.2298/TSCI140607003T), *Thermal Science* **21** (2017), no. 1A, 187–197 ([published PDF](https://thermalscience.rs/pdfs/papers-2015/TSCI140607003T.pdf)), Section 1, eqs. (1)–(17) ($\mathrm{(P1)}$), Section 2, eqs. (18)–(28), Theorem 1 and Corollary 2 ($\mathrm{(P2)}$ and the threshold $h_{\mathrm{crit}}$), and Section 3, eqs. (39)–(46), Theorems 3 and 4 and Corollary 5 (equivalence and bound on $\operatorname{erf}(\beta\xi)$).
- D. A. Tarzia, *An Explicit Solution for a Two-Phase Unidimensional Stefan Problem with a Convective Boundary Condition at the Fixed Face*, *MAT – Serie A* **8** (2004), 21–27, Theorems 1–2 and their proofs, pp. 23–25 (existence and uniqueness of the root $\lambda > 0$ of $F(\lambda) = \lambda$ iff $h_0 > h_{\mathrm{crit}}$).
