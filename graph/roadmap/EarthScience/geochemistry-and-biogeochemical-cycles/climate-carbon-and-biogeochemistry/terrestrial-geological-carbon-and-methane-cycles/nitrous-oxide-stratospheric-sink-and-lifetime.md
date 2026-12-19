# Atmospheric nitrous oxide two-box tropospheric–stratospheric lifetime

In a two-box troposphere–stratosphere model of nitrous oxide with surface sources, first-order exchange and destruction only in the stratosphere, the steady-state lifetime is $(M_T+M_S)/(k_sM_S)=1/k_s+1/k_{ts}+k_{st}/(k_sk_{ts})$, which exceeds both the stratospheric loss time $1/k_s$ and the transfer time $1/k_{ts}$.

Let $M_T,M_S\ge0$ be the tropospheric and stratospheric $\mathrm{N_2O}$ burdens (Tg N), $E>0$ the constant surface source into the troposphere, $k_{ts}>0$ and $k_{st}>0$ the first-order transfer rates from troposphere to stratosphere and back, and $k_s>0$ the first-order stratospheric loss rate by photolysis and reaction with $\mathrm{O(^1D)}$; there is no tropospheric chemical sink:

$$
\dot M_T=E-k_{ts}M_T+k_{st}M_S,\qquad \dot M_S=k_{ts}M_T-(k_{st}+k_s)M_S .
$$

The steady-state lifetime is total burden divided by total loss, $\tau=(M_T+M_S)/(k_sM_S)$.

**Theorem.** The system has the unique steady state $M_S^{\ast}=E/k_s$, $M_T^{\ast}=E(k_{st}+k_s)/(k_sk_{ts})$, which is globally exponentially stable, and at it

$$
\frac{M_T^{\ast}}{M_S^{\ast}}=\frac{k_{st}+k_s}{k_{ts}},\qquad \tau=\frac{1}{k_s}\Bigl(1+\frac{M_T^{\ast}}{M_S^{\ast}}\Bigr)=\frac{1}{k_s}+\frac{1}{k_{ts}}+\frac{k_{st}}{k_sk_{ts}} .
$$

Hence $\tau>1/k_s$, $\tau>1/k_{ts}$ and $\tau=(M_T^{\ast}+M_S^{\ast})/E$; the amplification over the stratospheric loss time is the reciprocal of the stratospheric share of the burden, $k_s\tau=1+M_T^{\ast}/M_S^{\ast}=\bigl(M_S^{\ast}/(M_T^{\ast}+M_S^{\ast})\bigr)^{-1}$. These are the only comparisons the model guarantees: $\tau$ can be shorter than the return time $1/k_{st}$. For comparison, the burden-over-loss lifetime estimated by Prather et al. for 2005–2010 is $116\pm9$ years; this is an observational estimate, not a claim that the atmosphere was at a strict steady state.

## Depends on

- [Only external sources change the total stock](../../box-models-with-internal-transfers/has-deriv-at-total-stock.md)

## Proof depends on

- [Only external sources change the total stock](../../box-models-with-internal-transfers/has-deriv-at-total-stock.md)

## Expansion

Adding the equations gives $\dot M_T+\dot M_S=E-k_sM_S$, so a steady state has $M_S^{\ast}=E/k_s$; the stratospheric equation then gives $k_{ts}M_T^{\ast}=(k_{st}+k_s)M_S^{\ast}$. The system matrix has trace $-(k_{ts}+k_{st}+k_s)<0$ and determinant $k_{ts}(k_{st}+k_s)-k_{st}k_{ts}=k_{ts}k_s>0$, so both eigenvalues have negative real part and the affine system converges exponentially to its unique equilibrium. Substituting the burden ratio into $\tau$ gives the closed form, and each of its three terms is positive.

## Sources

- M. J. Prather, J. Hsu, N. M. DeLuca, et al., Measuring and modeling the lifetime of nitrous oxide including its variability, J. Geophys. Res. Atmos. 120 (2015), 5693–5705, [DOI:10.1002/2015JD023267](https://doi.org/10.1002/2015JD023267)
- H. Tian, R. Xu, J. G. Canadell, et al., A comprehensive quantification of global nitrous oxide sources and sinks, Nature 586 (2020), 248–256, [DOI:10.1038/s41586-020-2780-0](https://doi.org/10.1038/s41586-020-2780-0)
