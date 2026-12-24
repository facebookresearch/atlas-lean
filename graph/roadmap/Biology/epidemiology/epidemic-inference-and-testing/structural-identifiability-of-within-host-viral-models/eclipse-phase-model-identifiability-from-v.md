# Eclipse-phase model identifiability from V

This page asks which parameters of the target-cell limited model with an eclipse phase and density-dependent killing can, in principle, be recovered from noise-free, unlimited observations of the viral load alone.

**Model 3 (eclipse phase).** Target cells $T$ are infected by virus $V$ at rate $\beta$ and enter an eclipse phase $I_1$, in which cells are infected but do not produce virus. They become productively infected cells $I_2$ at rate $k$, so $1/k$ is the average time spent in the eclipse phase. Productively infected cells are lost at rate $\delta I_2/(K_\delta + I_2)$, where $\delta$ is the maximum per capita death rate and $K_\delta$ is the $I_2$ level at which the death rate is half-maximal. They produce virus at rate $\pi$, and virus is cleared at rate $c$. All parameters are positive and unknown:

$$\dot T = -\beta T V,\qquad \dot I_1 = \beta TV - kI_1,\qquad \dot I_2 = kI_1 - \frac{\delta I_2}{K_\delta + I_2},\qquad \dot V = \pi I_2 - cV.$$

A model $\dot x = f(x,p)$, $y = g(x,p)$, with states $x$, parameter vector $p$ and observed output $y$, is **globally structurally identifiable** if $g(x,p) = g(x,\hat p)$ for all $t$ implies $p = \hat p$. Here the output is the viral load, $y = V$.

**Proposition (Model 3).** Model 3 from $V$: $\beta$, $k$, $c$, the ratio $\delta/K_\delta$ and the product $K_\delta\pi$ are globally identifiable.

## Remarks

The source's claims beyond the statement above. The tools DAISY, COMBOS and StructuralIdentifiability.jl agree on this result (Section 3.2 and Table 1). The source assesses practical identifiability from noisy, sparse data separately, with the profile likelihood (Section 6).

## Sources

- Y. R. Liyanage, N. Heitzman-Breen, N. Tuncer and S. M. Ciupe, "Identifiability investigation of within-host models of acute virus infection", Mathematical Biosciences and Engineering 21 (2024), Eqs. (2.1)–(2.7), Definitions 1–3, Proposition 3, Section 3.2 and Table 1, Section 6, <https://doi.org/10.3934/mbe.2024325>, PMCID: PMC12182237.
