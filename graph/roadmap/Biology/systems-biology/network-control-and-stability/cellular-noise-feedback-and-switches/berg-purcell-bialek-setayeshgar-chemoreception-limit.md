# Berg–Purcell and Bialek–Setayeshgar physical limit to chemoreception

This node covers the fundamental physical precision limit on cellular concentration sensing due to H. C. Berg and E. M. Purcell (1977) and its fluctuation–dissipation refinement by W. Bialek and S. Setayeshgar (2005). Consider a spherical cell (or permeable monitoring sphere / receptor patch) of linear radius $a > 0$ estimating an ambient ligand concentration $c > 0$ of molecules diffusing with diffusion coefficient $D > 0$ over a measurement time $T \gg a^2 / D$.

1. *Berg–Purcell limit* (1977): Counting diffusive arrivals (or time-averaging occupancy of a perfect receptor) constrains the minimum fractional estimation error to

$$
\frac{\delta c}{c} \ge \frac{1}{\sqrt{\gamma\, D\, a\, c\, T}}
$$

(with $\gamma = 4$ for a perfect spherical absorber, or $\gamma = \pi$ / $3\pi/5$ for a permeable monitoring sphere).
2. *Bialek–Setayeshgar theorem* (2005): Coupling equilibrium ligand–receptor binding kinetics ($k_{\text{on}}, k_{\text{off}}$) with 3D bulk diffusion via the fluctuation–dissipation theorem decomposes the exact minimum fractional variance into a sum of a diffusion-limited term and a binding-unbinding shot-noise term:

$$
\left(\frac{\delta c}{c}\right)^2 \ge \frac{1}{\pi D a c T} + \frac{1}{k_{\text{on}} c (1 - \bar{n}) T}.
$$

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Autocorrelation function of the Poisson particle count inside a sphere of radius $a$ under 3D Brownian diffusion, yielding the Berg–Purcell variance formula $\operatorname{Var}(\bar{N}_T) / \langle N \rangle^2 \sim (\text{const}\cdot D a c T)^{-1}$.
2. Exact Smoluchowski arrival-rate bound for a perfectly absorbing sphere ($4\pi D a c T$).
3. Coupled diffusion–binding linear-response calculation via the fluctuation–dissipation theorem proving the Bialek–Setayeshgar additive diffusion + receptor-kinetics bound.

## Sources

- H. C. Berg and E. M. Purcell, "Physics of chemoreception", *Biophysical Journal* 20 (1977), 193–219.
- W. Bialek and S. Setayeshgar, "Physical limits to biochemical signaling", *Proceedings of the National Academy of Sciences* 102 (2005), 10040–10045.
