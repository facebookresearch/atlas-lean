# Gibbs-Konovalov Azeotrope Theorem

In a binary liquid-vapour equilibrium at fixed temperature, the slope of the bubble-pressure curve is proportional to the difference between vapour and liquid compositions. Hence the pressure is stationary in composition exactly at an azeotrope, where both phases have the same composition.

Fix a temperature $T$. Let $g(p, x)$ be the molar Gibbs energy of the liquid as a function of pressure $p$ and liquid mole fraction $x \in (0,1)$ of component 2, and $g^{\mathrm{v}}(p, y)$ that of the vapour with vapour mole fraction $y$; assume both are $C^2$ on open sets. Put $v^{\mathrm{l}} = \partial_p g$, $v^{\mathrm{v}} = \partial_p g^{\mathrm{v}}$, and define liquid chemical potentials $\mu_1 = g - x \partial_x g$ and $\mu_2 = g + (1 - x) \partial_x g$, similarly for the vapour. Let $(x_-, x_+) \subset (0, 1)$ and let $x \mapsto (p(x), y(x))$ be a $C^1$ curve of two-phase equilibrium, meaning $\mu_i(p(x), x) = \mu_i^{\mathrm{v}}(p(x), y(x))$ for $i = 1, 2$. Assume material stability $\partial_x^2 g(p(x), x) > 0$ and set

$$
\Delta(x) = v^{\mathrm{v}}(p(x), y(x)) - v^{\mathrm{l}}(p(x), x) - (y(x) - x) \, \partial_x v^{\mathrm{l}}(p(x), x) .
$$

Then for every $x \in (x_-, x_+)$,

$$
\Delta(x) \, \frac{dp}{dx} = (y(x) - x) \, \partial_x^2 g(p(x), x) .
$$

Consequently, if $\Delta(x) \neq 0$, then $dp/dx = 0$ if and only if $y(x) = x$; every interior local extremum of $p$ at which $\Delta \neq 0$ is an azeotrope; and where $\Delta > 0$ the sign of $dp/dx$ equals the sign of $y - x$. The analogous identity at fixed pressure, for Gibbs energies that are $C^2$ in temperature and composition, is

$$
\Sigma(x) \, \frac{dT}{dx} = - (y(x) - x) \, \partial_x^2 g(T(x), x), \qquad \Sigma = s^{\mathrm{v}} - s^{\mathrm{l}} - (y - x) \, \partial_x s^{\mathrm{l}} ,
$$

with molar entropies $s = -\partial_T g$, so the boiling temperature is stationary exactly at an azeotrope wherever $\Sigma \neq 0$.

## Context

Azeotropes limit separation by distillation, and this theorem explains why they coincide with maxima or minima of vapour pressure or boiling point. The companion sign rule, Konovalov's first law, says that the vapour is enriched in the component whose addition raises the total vapour pressure.

## Depends on

None.

## Proof depends on

None.

## Expansion

Differentiating the definitions gives the liquid Gibbs-Duhem relation $(1 - x) \, d\mu_1 + x \, d\mu_2 = v^{\mathrm{l}} \, dp$ at fixed $T$, and likewise $(1 - y) \, d\mu_1 + y \, d\mu_2 = v^{\mathrm{v}} \, dp$ along the equilibrium curve, where the chemical potentials agree. Subtracting yields $(v^{\mathrm{v}} - v^{\mathrm{l}}) \, dp = (y - x) \, d(\mu_2 - \mu_1)$, and since $\mu_2 - \mu_1 = \partial_x g$ in the liquid, $d(\mu_2 - \mu_1) = \partial_x^2 g \, dx + \partial_x v^{\mathrm{l}} \, dp$. Rearranging gives the displayed identity, and the stationarity and sign statements follow from $\partial_x^2 g > 0$. The fixed-pressure version repeats the computation with the entropic Gibbs-Duhem relation $(1 - x) \, d\mu_1 + x \, d\mu_2 = -s^{\mathrm{l}} \, dT$. Prerequisites are a two-component molar Gibbs-energy model with its chemical potentials, the Gibbs-Duhem identity derived from these definitions, and the chain rule along a $C^1$ coexistence curve.

## Sources

- [I. Prigogine and R. Defay, Chemical Thermodynamics (trans. D. H. Everett), Longmans, Green (1954), Ch. XXVIII (Azeotropy); see also J. S. Rowlinson and F. L. Swinton, Liquids and Liquid Mixtures, 3rd ed., Butterworth (1982), Ch. 4.](https://doi.org/10.1016/C2013-0-04114-X)
