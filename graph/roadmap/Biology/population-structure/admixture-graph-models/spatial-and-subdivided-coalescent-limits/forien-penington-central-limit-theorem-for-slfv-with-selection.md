# Forien and Penington's central limit theorem for the spatial Lambda-Fleming-Viot process with selection

For the SLFV with frequency-dependent selection and fixed-radius events, as impact and selection vanish the rescaled allele frequencies converge to a Fisher-KPP-type PDE, and their fluctuations to a linear SPDE driven by white noise.

Fix $u, s \in (0,1]$, $R \gt 0$ and $d \ge 1$, sequences $\varepsilon_N, \delta_N \downarrow 0$, and an initial profile $w_0$ with bounded derivatives up to order four. Let $q^N$ be the spatial $\Lambda$-Fleming-Viot process with selection on $\mathbb R^d$ with events of radius $R$, impact $u_N = \varepsilon_Nu$, selection parameter $s_N = \delta_N^2s$, a smooth selection function $F$ of the source's polynomial form, and $q^N_0(x) = w_0(\delta_Nx)$. Set $\bar q^N_t(x) = q^N_{t/(\varepsilon_N\delta_N^2)}(x/\delta_N)$, let $V_R = |B(0,R)|$, and let $f^N$ solve the nonlocal equation $\partial_tf^N = uV_R(\frac{2R^2}{d+2}\mathcal L^{(r_N)}f^N - s\,\overline{F(f^N)})$ with $f^N_0 = w_0$, where $r_N = \delta_NR$ and $\mathcal L^{(r)}$ is the discrete Laplacian given by ball averages.

**Theorem (Forien and Penington, 2017).** If $\varepsilon_N = o(\delta_N^{d+2})$, then $\bar q^N$ converges in $L^1$ and in probability to the solution $f$ of $\partial_tf = uV_R(\frac{R^2}{d+2}\Delta f - sF(f))$, $f_0 = w_0$, and $Z^N = (\varepsilon_N\delta_N^{d-2})^{-1/2}(\bar q^N - f^N)$ converges in distribution in $D([0,T], \mathcal S'(\mathbb R^d))$ to the solution of

$$
dz_t = uV_R\Bigl(\frac{R^2}{d+2}\Delta z_t - sF'(f_t)\,z_t\Bigr)dt + uV_R\sqrt{f_t(1-f_t)}\,dW_t, \qquad z_0 = 0,
$$

where $W$ is space-time white noise. The fluctuations are centred at $f^N$, not at the limit $f$, because the difference $f^N - f$ can be larger than the fluctuation scale. With stable radii of reproduction events the source proves the analogous result with a fractional Laplacian and a noise that is white in time but coloured in space, and it applies the theorem to the drift load of a population with heterozygote advantage.

## Depends on

- [Spatial Λ-Fleming–Viot lineages exist when ∫ u r^d ζ is finite](../../../coalescent-theory/structured-coalescent/slfv-dual-lineages-under-int-u-r-d-zeta-infinity.md)
- [Space-time white noise](../../../../Probability/stochastic-processes/stochastic-heat-equation-and-kpz/space-time-white-noise-and-walsh-integral.md)

## Proof depends on

- [Martingale central limit theorem for bounded increments](../../../../Probability/central-limit-theorems/martingale-central-limit-theorem.md)
- [Existence and uniqueness of Walsh mild solutions to the 1D stochastic heat equation](../../../../Probability/stochastic-processes/stochastic-heat-equation-and-kpz/stochastic-heat-equation-walsh-mild-solution.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The spatial $\Lambda$-Fleming-Viot process with general frequency-dependent selection and its martingale problem.
2. The diffusive rescaling with time $1/(\varepsilon_N\delta_N^2)$ and space $1/\delta_N$, the deterministic approximations $f^N$ and their convergence to $f$.
3. Tightness of $Z^N$ in the space of tempered distributions, identification of the limiting linear SPDE, and the stable-radii counterpart.

## Sources

- [Forien and Penington, *A central limit theorem for the spatial Lambda-Fleming-Viot process with selection*, Electronic Journal of Probability (2017)](https://doi.org/10.1214/16-EJP20)
