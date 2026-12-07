# Target-cell limited model identifiability from V

This page asks which parameters of the classical target-cell limited model of acute virus infection can, in principle, be recovered from noise-free, unlimited observations of the viral load alone, using the differential-algebra approach to structural identifiability.

**Model 1 (target-cell limited).** Target cells $T$ are infected by virus $V$ at rate $\beta$ and become infected cells $I$. Infected cells die at per capita rate $\delta$ and produce virus at rate $\pi$, and virus is cleared at rate $c$. All parameters are positive and unknown:
$$\dot T = -\beta T V,\qquad \dot I = \beta T V - \delta I,\qquad \dot V = \pi I - cV.$$

A model $\dot x = f(x,p)$, $y = g(x,p)$, with states $x$, parameter vector $p$ and observed output $y$, is **globally structurally identifiable** if $g(x,p) = g(x,\hat p)$ for all $t$ implies $p = \hat p$, and locally so if this holds in a neighbourhood of $\hat p$. In the differential-algebra approach, eliminating unobserved states yields input–output equations whose coefficient vector $c(p)$ must determine $p$. Here the output is the viral load, $y = V$.

**Proposition (Model 1).** From unlimited observations of $V(t)$, writing $V^{(r)}$ for the $r$-th derivative, the input–output equation is
$$0 = V^{(3)}V - V^{(2)}V^{(1)} + \beta V^{(2)}V^2 + (c+\delta)V^{(2)}V - (c+\delta)\big(V^{(1)}\big)^2 + \beta(c+\delta)V^{(1)}V^2 + \beta c\delta V^3,$$
with coefficients $\{\beta,\ c+\delta,\ c\delta\}$. Hence $\beta$ is globally identifiable, $c$ and $\delta$ are only locally identifiable (they can be swapped), and $\pi$ is not identifiable; with known initial conditions the model is globally identifiable.

## Expansion

In Model 1, $V$ is the only observed state; differentiating $\dot V = \pi I - cV$ twice and substituting the $I$ and $T$ equations eliminates $T$ and $I$. The parameter $\pi$ cancels because only $\pi I$ enters the output, so the scale of $I$ (and with it $\pi$) is lost, and the symmetric pair $c+\delta$, $c\delta$ determines $\{c,\delta\}$ only as an unordered pair. The tools DAISY, COMBOS and StructuralIdentifiability.jl agree on this result; practical identifiability from noisy, sparse data is weaker still and is assessed separately by Monte Carlo simulation and profile likelihood.

## Sources

- Y. R. Liyanage, N. Heitzman-Breen, N. Tuncer and S. M. Ciupe, "Identifiability investigation of within-host models of acute virus infection", Mathematical Biosciences and Engineering 21 (2024), Proposition 1 and Eq. (3.3), <https://doi.org/10.3934/mbe.2024325>, PMCID: PMC12182237.
