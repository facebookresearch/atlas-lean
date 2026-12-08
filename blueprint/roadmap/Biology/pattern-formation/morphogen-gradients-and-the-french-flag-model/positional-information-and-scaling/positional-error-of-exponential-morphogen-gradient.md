# Positional error and optimal decay length of a morphogen gradient

For a steady exponential morphogen profile $c(x) = c_0 e^{-x / \lambda}$ subject to shot-noise concentration variance $\sigma_c^2(x) = \alpha c(x)$, the linearized positional error $\sigma_x(x) = \sigma_c(x) / |c'(x)|$ attains a unique minimum at $\lambda^* = x$ under fixed source flux $j_0 = D c_0 / \lambda$.

**Setting.** Let $c(x) = c_0 e^{-x/\lambda}$ be the exponential morphogen profile with $c_0, \lambda, D > 0$, source flux $j_0 = D c_0 / \lambda > 0$, and readout position $x > 0$. Given local measurement standard deviation $\sigma_c(x) = \sqrt{\alpha c(x)}$ with noise prefactor $\alpha > 0$, define the **linearized positional error**

$$\sigma_x(x) = \frac{\sigma_c(x)}{|c'(x)|} = \lambda\, \frac{\sigma_c(x)}{c(x)}.$$

**Theorem (Optimal morphogen decay length).** Fix $x > 0$, $\alpha > 0$, and $D > 0$.

**Fixed source flux ($j_0 > 0$ fixed, $c_0 = j_0 \lambda / D$):**

$$\sigma_x(\lambda) = \sqrt{\frac{\alpha D}{j_0}}\, \lambda^{1/2}\, e^{x / (2\lambda)} \qquad (\lambda > 0),$$

which is strictly decreasing on $(0, x)$, strictly increasing on $(x, \infty)$, and uniquely minimized at $\lambda^* = x$.

## Remarks

**The source's claims beyond the statement above.** Tostevin, ten Wolde and Howard (2007), Results, "Single-Gradient Model": "for fixed $x_T$, and for $\lambda \gg x_T$, the value of $|\langle \rho'(x_T)\rangle|$ tends to a constant $J/D$, independent of $x_T$. However, as $\lambda$ increases, $\langle \rho(x_T)\rangle$ increases and therefore the absolute size of the fluctuations in the density also increases. Therefore, for large and increasing values of $\lambda$, $w \propto \langle \rho(x_T)^{1/2}\rangle / |\langle \rho'(x_T)\rangle|$ must be increasing. Now if $\lambda$ is smaller than $x_T$ and decreasing, when computing the width $\propto \langle \rho(x_T)^{1/2}\rangle / |\langle \rho'(x_T)\rangle|$, the presence of the square root means that the numerator decreases much more slowly than the denominator. Hence, the width must again increase as $\lambda$ is decreased for small $\lambda$."

## Expansion

Statement prerequisites:

- [Steady-state exponential morphogen profile](../profile.md)
- [Slope of the morphogen profile](../has-deriv-at-profile.md)
- [Decay length of a morphogen gradient](../decay-length.md)

Proof prerequisites:

- [Steady-state exponential morphogen profile](../profile.md)
- [Slope of the morphogen profile](../has-deriv-at-profile.md)

## Sources

- F. Tostevin, P. R. ten Wolde, and M. Howard, "Fundamental Limits to Position Determination by Concentration Gradients", *PLoS Computational Biology* 3(4) (2007), e78, Sec. "Results" and "Methods". <https://doi.org/10.1371/journal.pcbi.0030078>
- T. Gregor, D. W. Tank, E. F. Wieschaus, and W. Bialek, "Probing the Limits to Positional Information", *Cell* 130(1) (2007), 153–164. <https://doi.org/10.1016/j.cell.2007.05.025>
