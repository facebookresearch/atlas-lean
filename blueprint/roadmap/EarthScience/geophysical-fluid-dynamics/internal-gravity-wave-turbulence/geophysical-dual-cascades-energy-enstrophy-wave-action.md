# Dual energy, enstrophy, helicity, and wave-action cascades in geophysical turbulence

Whenever a conservative nonlinear fluid or wave system possesses two positive-definite spectral invariants whose weight ratio increases strictly with wavenumber, steady forced-dissipative balance forces the low-wavenumber-weighted invariant to cascade inversely and the high-wavenumber-weighted invariant to cascade directly in wide inertial ranges.

**Theorem (Abstract dual-invariant Fjørtoft cascade theorem).** Let $w_1, w_2 : (0, \infty) \to (0, \infty)$ be continuous spectral weights such that the ratio $r(k) := w_2(k) / w_1(k)$ is strictly increasing on $(0, \infty)$ with $\lim_{k \to 0^+} r(k) = 0$ and $\lim_{k \to +\infty} r(k) = +\infty$. Suppose a conservative nonlinear triad or quartet interaction preserves both $I_1 = \int_0^\infty w_1(k) E(k) \, dk$ and $I_2 = \int_0^\infty w_2(k) E(k) \, dk$, and consider a steady forced-dissipative balance with injection at shell $k_f > 0$ at rates $\varepsilon_1 > 0$ and $\varepsilon_2 = r(k_f) \varepsilon_1$, infrared sinks in $k \le k_- < k_f$ with rates $\varepsilon_{1,-} \ge 0$ and $0 \le \varepsilon_{2,-} \le r(k_-) \varepsilon_{1,-}$, and ultraviolet sinks in $k \ge k_+ > k_f$ with rates $\varepsilon_{1,+} \ge 0$ and $\varepsilon_{2,+} \ge r(k_+) \varepsilon_{1,+}$, satisfying $\varepsilon_{1,-} + \varepsilon_{1,+} = \varepsilon_1$ and $\varepsilon_{2,-} + \varepsilon_{2,+} = \varepsilon_2$. Then

$$
\frac{\varepsilon_{1,+}}{\varepsilon_1} \le \frac{r(k_f)}{r(k_+)}, \qquad \frac{\varepsilon_{2,-}}{\varepsilon_2} \le \frac{r(k_-)}{r(k_f)}.
$$

Consequently, in the wide inertial-range limit $r(k_-)/r(k_f) \to 0$ and $r(k_f)/r(k_+) \to 0$, $I_1$ is dissipated entirely in the infrared ($\varepsilon_{1,-}/\varepsilon_1 \to 1$) while $I_2$ is dissipated entirely in the ultraviolet ($\varepsilon_{2,+}/\varepsilon_2 \to 1$). This unifies quasi-geostrophic energy–enstrophy cascades ($r(k) = k^2$), four-wave wave-action–energy cascades ($r(k) = \omega(k)$), and homochiral energy–helicity cascades ($r(k) = 2k$).

## Remarks

In rotating stably stratified three-dimensional Boussinesq turbulence parameterized by Rossby number $\mathrm{Ro}$ and Froude number $\mathrm{Fr}$, the loss of a second sign-definite invariant allows split cascades combining an inverse balanced quasi-geostrophic flux with a direct internal-wave and three-dimensional eddy flux (Alexakis and Biferale 2018, Sections 5–6).

## Depends on

- [Sign-indefinite helicity and the homochiral inverse energy cascade](sign-indefinite-helicity-and-homochiral-inverse-cascade.md)
- [Fjørtoft dual-cascade direction for four-wave turbulence](../../../Physics/waves-and-acoustics/weak-wave-turbulence/fjortoft-dual-cascade-direction-for-four-wave-turbulence.md)
- [Energy and enstrophy conservation in a quasigeostrophic channel](../quasigeostrophic-energy-and-enstrophy/energy-and-enstrophy-conservation-in-a-quasigeostrophic-channel.md)

## Proof depends on

- [Fjørtoft dual-cascade direction for four-wave turbulence](../../../Physics/waves-and-acoustics/weak-wave-turbulence/fjortoft-dual-cascade-direction-for-four-wave-turbulence.md)

## Sources

- A. Alexakis and L. Biferale, *Cascades and transitions in turbulent flows*, Phys. Rep. 767–769 (2018), 1–101, Sections 2, 5, and 6, [DOI:10.1016/j.physrep.2018.08.001](https://doi.org/10.1016/j.physrep.2018.08.001).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Chapters 11–12, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
