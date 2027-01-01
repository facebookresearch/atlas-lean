# Two-population macroscopic model of the human circadian clock

The two-population macroscopic model splits the suprachiasmatic clock into a ventral, light-receiving cluster and a dorsal cluster. Each cluster is described by its collective amplitude and mean phase, the clusters are coupled within and between each other, and light acts on the ventral cluster only.

**Definition.** Let $R_v,R_d\in(0,1]$ and $\psi_v,\psi_d$ be the collective amplitudes and mean phases of the ventral and dorsal populations, and let $B(t)$ be the processed light input of the [single-population macroscopic model](macroscopic-model-of-the-human-circadian-clock.md). Solutions are considered only on the maximal time interval on which $0<R_v\le1$ and $0<R_d\le1$ (taken here). With dispersion $\gamma>0$, median frequencies $\omega_v,\omega_d$, couplings $K_{vv},K_{dd},K_{vd},K_{dv}$ (written $K_{from,to}$) and the light constants $\sigma,A_1,A_2,\beta_{L1},\beta_{L2}$, the model is

$$\dot R_v=-\gamma R_v+\frac{K_{vv}}2R_v(1-R_v^4)+\frac{K_{dv}}2R_d(1-R_v^4)\cos(\psi_d-\psi_v)+L_R(R_v,\psi_v),$$

$$\dot R_d=-\gamma R_d+\frac{K_{dd}}2R_d(1-R_d^4)+\frac{K_{vd}}2R_v(1-R_d^4)\cos(\psi_d-\psi_v),$$

$$\dot\psi_v=\omega_v+\frac{K_{dv}}2R_d\Bigl(\frac1{R_v}+R_v^3\Bigr)\sin(\psi_d-\psi_v)+L_\psi(R_v,\psi_v),\qquad \dot\psi_d=\omega_d-\frac{K_{vd}}2R_v\Bigl(\frac1{R_d}+R_d^3\Bigr)\sin(\psi_d-\psi_v),$$

with

$$L_R=\frac{A_1}2B(t)(1-R_v^4)\cos(\psi_v+\beta_{L1})+\frac{A_2}2B(t)R_v(1-R_v^8)\cos(2\psi_v+\beta_{L2}),$$

$$L_\psi=\sigma B(t)-\frac{A_1}2B(t)\Bigl(\frac1{R_v}+R_v^3\Bigr)\sin(\psi_v+\beta_{L1})-\frac{A_2}2B(t)(1+R_v^8)\sin(2\psi_v+\beta_{L2}).$$

The [processed light](processed-light.md) uses the same nonnegative light schedule $L$ and positive constants $\alpha_0,\delta,G,I_0,p$ as in the single-population model. Its state $n$ satisfies $\dot n=60[\alpha(L)(1-n)-\delta n]$, where $\alpha(L)=\alpha_0L^p/(L^p+I_0)$ and $B=G(1-n)\alpha(L)$. No separate bound is placed on $n$. The frequencies, couplings and light-response constants are real, without sign restrictions.

As in the single-population model, we use the integral convention. Between any two times in the nonempty interval of solution, each of the five rates is integrable and its oriented integral equals the change in that coordinate. An extension to a larger interval must keep the parameters and light schedule fixed and agree on all five coordinates throughout the original interval. Maximality excludes every such proper extension.

## Context

With the light-processing variable this is a five-dimensional model. The separate couplings within and between the clusters allow finer adjustment of the circadian waveform than the single-population model. Its fits to human data and the comparisons with other models are empirical.

## Expansion

This page is a definition. As in the single-population model, the terms in $1/R_v$ and $1/R_d$ restrict the equations to positive amplitudes, and no continuation of solutions through a zero amplitude is stated.

## Sources

- K. M. Hannay, V. Booth and D. B. Forger, "Macroscopic Models for Human Circadian Rhythms", *Journal of Biological Rhythms* 34(6) (2019) 658–671, <https://doi.org/10.1177/0748730419878298>; published version, public-access repository copy at <https://par.nsf.gov/servlets/purl/10173129>: Results, "Two-population model" and Figure 2, the equations of the two-population model.
