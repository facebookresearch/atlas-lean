# Closed-ball mass ratios and the Radon–Nikodym derivative

Let $X$ be a second-countable metric space with the [Besicovitch covering property](../../../../../MeasureTheory/differentiation-of-measures/the-besicovitch-covering-property/a-metric-space-excluding-large-satellite-configu.md), equipped with its Borel $\sigma$-algebra. Let $\rho$ and $\nu$ be locally finite measures on $X$. Write $C(x,r)=\{z\in X:d(x,z)\le r\}$. For $\nu$-almost every $x$,

$$
\lim_{r\downarrow0}\frac{\rho(C(x,r))}{\nu(C(x,r))}=\frac{d\rho_{\mathrm{ac}}}{d\nu}(x),
$$

where $\rho_{\mathrm{ac}}$ is the absolutely continuous part of $\rho$ relative to $\nu$. The radii are positive and the limit is in $[0,+\infty]$. Division means multiplication by the reciprocal, with $0^{-1}=+\infty$, $(+\infty)^{-1}=0$ and $0\cdot(+\infty)=0$. No absolute continuity of $\rho$ is required. If $\nu=0$ the assertion is vacuous.

## Sources

- Mathlib, [`Besicovitch.ae_tendsto_rnDeriv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Covering/Besicovitch.lean#L1072-L1081).
