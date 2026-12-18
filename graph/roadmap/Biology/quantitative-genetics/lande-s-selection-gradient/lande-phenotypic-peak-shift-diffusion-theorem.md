# Lande's phenotypic peak-shift and genetic drift diffusion theorem

This node covers R. Lande's diffusion theorem (1976, 1985) quantifying the interplay of stabilizing selection and random genetic drift for a polygenic mean phenotype $\bar{z}(t)$ evolving on a multimodal adaptive landscape $\bar{W}(\bar{z})$. In a finite population of effective size $N_e$ with constant additive genetic variance $G$ and phenotypic variance $P$, Lande modeled the mean phenotype $\bar{z}_t$ by the one-dimensional stochastic differential equation

$$
d\bar{z}_t = G\,\frac{\partial \ln \bar{W}(\bar{z}_t)}{\partial \bar{z}}\,dt + \sqrt{\frac{G}{N_e}}\,dB_t.
$$

Lande proved that the stationary probability density of the population mean is proportional to $\bar{W}(\bar{z})^{2 N_e}$ (Wright's shifting-balance formula for quantitative traits), and—using Kramers / Freidlin–Wentzell first-passage asymptotics—that when $\bar{W}$ has two peaks separated by a fitness valley of depth $\Delta \ln \bar{W} = \ln(\bar{W}_{\text{peak}} / \bar{W}_{\text{valley}}) > 0$, the expected waiting time for a drift-induced peak shift scales exponentially as $\exp(2 N_e \Delta \ln \bar{W})$ (with exact prefactor determined by the curvatures at the peak and valley).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Derivation of Lande's SDE $d\bar{z}_t = G (\ln \bar{W})'(\bar{z}_t)\,dt + \sqrt{G/N_e}\,dB_t$ and its Fokker–Planck equation.
2. Exact stationary distribution $\pi(\bar{z}) \propto \bar{W}(\bar{z})^{2 N_e}$ via the speed measure of the 1D diffusion.
3. Exact mean first-passage integral and Laplace/Kramers asymptotic formula for the peak-shift waiting time across a fitness valley $\Delta \ln \bar{W}$.

## Sources

- R. Lande, "Natural selection and random genetic drift in phenotypic evolution", *Evolution* 30 (1976), 314–334.
- R. Lande, "Expected time for random genetic drift of a population between stable phenotypic states", *Proceedings of the National Academy of Sciences* 82 (1985), 7641–7645.
