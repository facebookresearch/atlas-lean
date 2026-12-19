# Terrestrial vegetation–soil carbon pools and Q10 respiration warming loss

In the linear two-pool model in which constant net primary production feeds vegetation carbon, litterfall feeds soil carbon and soil respiration follows a $Q_{10}$ law, the steady state $(\mathrm{NPP}\,\tau_v,\mathrm{NPP}\,\tau_s(T))$ is unique and globally stable, and equilibrium soil carbon strictly declines with warming.

Let $C_v(t),C_s(t)\ge0$ be vegetation and soil carbon (PgC), let $\mathrm{NPP}=\mathrm{GPP}-R_a>0$ be the constant net primary production (gross primary production minus autotrophic respiration, in PgC per year), let $\tau_v>0$ be the vegetation residence time, and let the soil residence time at temperature $T$ be

$$
\tau_s(T)=\tau_{s0}\,Q_{10}^{-(T-T_0)/10},\qquad \tau_{s0}>0,\quad Q_{10}>1,
$$

where $T$ and the reference $T_0$ are in degrees Celsius, so only the difference $T-T_0$ in kelvin enters. The pools obey

$$
\dot C_v=\mathrm{NPP}-\frac{C_v}{\tau_v},\qquad \dot C_s=\frac{C_v}{\tau_v}-\frac{C_s}{\tau_s(T)},
$$

with heterotrophic respiration $R_h=C_s/\tau_s(T)$; NPP is assumed independent of $T$.

**Theorem.** For fixed $T$: (1) the unique steady state is $C_v^{\ast}=\mathrm{NPP}\,\tau_v$, $C_s^{\ast}(T)=\mathrm{NPP}\,\tau_s(T)$, every solution converges to it exponentially, the system matrix having eigenvalues $-1/\tau_v$ and $-1/\tau_s(T)$, and the ecosystem turnover time is $(C_v^{\ast}+C_s^{\ast})/\mathrm{NPP}=\tau_v+\tau_s(T)$; (2) $C_s^{\ast}$ is strictly decreasing in $T$, with $dC_s^{\ast}/dT=-(\ln Q_{10}/10)\,C_s^{\ast}<0$; (3) after a step warming from $T_0$ to $T_1=T_0+\Delta T$ with $\Delta T>0$, starting at the old steady state, $C_v$ stays at $C_v^{\ast}$ and

$$
C_s(t)=C_s^{\ast}(T_1)+\bigl(C_s^{\ast}(T_0)-C_s^{\ast}(T_1)\bigr)e^{-t/\tau_s(T_1)},
$$

so the net soil release, the excess of respiration over litter input, is

$$
\int_0^\infty\bigl(R_h(t)-\mathrm{NPP}\bigr)\,dt=C_s^{\ast}(T_0)\bigl(1-Q_{10}^{-\Delta T/10}\bigr)>0 .
$$

The time integral of $R_h$ itself diverges, since $R_h\to\mathrm{NPP}>0$.

## Depends on

- [Only external sources change the total stock](../../box-models-with-internal-transfers/has-deriv-at-total-stock.md)

## Proof depends on

None.

## Expansion

The system is linear and lower triangular, so its eigenvalues are the diagonal entries $-1/\tau_v$ and $-1/\tau_s(T)$, both negative, and the unique equilibrium is globally exponentially stable. Setting the derivatives to zero gives $C_v^{\ast}=\mathrm{NPP}\,\tau_v$, so litterfall $C_v^{\ast}/\tau_v$ equals NPP and $C_s^{\ast}=\mathrm{NPP}\,\tau_s$. Item 2 differentiates $\tau_s(T)$. In item 3 the vegetation equation does not involve $T$, so $C_v$ remains at steady state, litter input stays NPP, and $\dot C_s=\mathrm{NPP}-R_h$; integrating gives $\int_0^\infty(R_h-\mathrm{NPP})\,dt=C_s(0)-\lim_{t\to\infty}C_s(t)=C_s^{\ast}(T_0)-C_s^{\ast}(T_1)$, with $C_s^{\ast}(T_1)/C_s^{\ast}(T_0)=Q_{10}^{-\Delta T/10}$.

## Sources

- G. Bonan, Ecological Climatology: Concepts and Applications, 3rd ed., Cambridge University Press (2015), Chapter 21 and Section 24.4, [DOI:10.1017/CBO9781107339200](https://doi.org/10.1017/CBO9781107339200)
- E. A. Davidson and I. A. Janssens, Temperature sensitivity of soil carbon decomposition and feedbacks to climate change, Nature 440 (2006), 165–173, [DOI:10.1038/nature04514](https://doi.org/10.1038/nature04514)
