# Density-dependent killing: identifiability from V

This page asks which parameters of the target-cell limited model with density-dependent killing of infected cells can, in principle, be recovered from noise-free, unlimited observations of the viral load alone.

**Model 2 (density-dependent killing).** Target cells $T$ are infected by virus $V$ at rate $\beta$ and become infected cells $I$. Infected cells are lost at rate $\delta I/(K_\delta + I)$, where $\delta$ is the maximum per capita death rate and $K_\delta$ is the infected cell population at which the death rate is half-maximal. Infected cells produce virus at rate $\pi$, and virus is cleared at rate $c$. All parameters are positive and unknown:
$$\dot T = -\beta T V,\qquad \dot I = \beta T V - \frac{\delta I}{K_\delta + I},\qquad \dot V = \pi I - cV.$$

A model $\dot x = f(x,p)$, $y = g(x,p)$, with states $x$, parameter vector $p$ and observed output $y$, is **globally structurally identifiable** if $g(x,p) = g(x,\hat p)$ for all $t$ implies $p = \hat p$. Here the output is the viral load, $y = V$.

**Proposition (Model 2).** Model 2 from $V$: $\beta$ and $c$ are globally identifiable, and so are the products $\delta\pi$ and $K_\delta\pi$, but not $\delta, \pi, K_\delta$ individually; fixing any one of them makes the model identifiable.

## Expansion

Saturating killing introduces the combinations $\delta\pi$ and $K_\delta\pi$, reflecting that infected-cell abundance can be rescaled against viral production. The tools DAISY, COMBOS and StructuralIdentifiability.jl agree on this result; practical identifiability from noisy, sparse data is weaker still and is assessed separately by Monte Carlo simulation and profile likelihood.

## Sources

- Y. R. Liyanage, N. Heitzman-Breen, N. Tuncer and S. M. Ciupe, "Identifiability investigation of within-host models of acute virus infection", Mathematical Biosciences and Engineering 21 (2024), Proposition 2, <https://doi.org/10.3934/mbe.2024325>, PMCID: PMC12182237.
