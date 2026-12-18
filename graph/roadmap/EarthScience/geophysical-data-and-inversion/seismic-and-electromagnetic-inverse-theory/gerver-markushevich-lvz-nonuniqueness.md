# Gerver–Markushevich low-velocity-zone non-uniqueness

When a spherically symmetric velocity profile has low-velocity zones, travel times see each zone only through the distribution of its slowness values, so the velocity inside the zone is not unique and depths beneath it are determined only once that distribution is fixed.

Let $0<r_0<R$, let $v:[r_0,R]\to(0,\infty)$ be a radial wave speed and $\eta(r)=r/v(r)$, with $\eta$ continuous and piecewise $C^1$ on $[r_0,R]$. Put $m(r)=\min_{s\in[r,R]}\eta(s)$. A radius $r$ is visible if $\eta(r)=m(r)$; let $V$ be the set of visible radii and assume $r_0\in V$. Assume the complement $[r_0,R]\setminus V$ is a finite union of disjoint open intervals $(a_k,b_k)$, $k=1,\dots,K$ (the waveguides, or low-velocity zones). Continuity forces

$$\eta(a_k)=\eta(b_k)=:q_k,\qquad \eta(r)>q_k\quad\text{for}\quad r\in(a_k,b_k).$$

Assume that at every $r\in V$ other than the points $b_k$, the one-sided derivatives of $\eta$ taken from within $V$ are positive. For $p\in(\eta(r_0),\eta(R))$ with $p\ne q_k$ for all $k$, a ray from a surface source with ray parameter $p$ turns at $r_p=\inf\{r:\eta(s)>p\ \text{for all}\ s\in(r,R]\}\in V$ and emerges at epicentral distance

$$\Delta(p)=2\int_{r_p}^{R}\frac{p\,dr}{r\sqrt{\eta(r)^2-p^2}}.$$

For each waveguide define the distribution function, with respect to the measure $dr/r$,

$$N_k(s)=\int_{\{r\in(a_k,b_k):\,\eta(r)>s\}}\frac{dr}{r},\qquad s\ge q_k.$$

Then:

1. (Uniqueness above the first waveguide) On $V\cap[b_1^*,R]$, where $b_1^*$ is the largest $b_k$, the function $\Delta$ determines $\eta$ uniquely by the Herglotz–Wiechert formula.

2. (Invisibility of the internal structure) The function $p\mapsto\Delta(p)$, and likewise the travel time $T(p)$, depend on the restriction of $\eta$ to $(a_k,b_k)$ only through $q_k$ and $N_k$. In particular, if $\tilde\eta$ coincides with $\eta$ outside $(a_k,b_k)$ and is defined inside by the reflection $\tilde\eta(r)=\eta(a_kb_k/r)$, then $\tilde\eta$ produces exactly the same travel-time data; it differs from $\eta$ unless $\eta$ is symmetric under $r\mapsto a_kb_k/r$ on that waveguide. Hence the velocity inside a waveguide is not determined by travel times.

3. (Corrected inversion beneath waveguides) For every admissible $p_1$,

    $$\ln\frac{R}{r_{p_1}}=\frac{1}{\pi}\int_{p_1}^{\eta(R)}\frac{\Delta(p)\,dp}{\sqrt{p^2-p_1^2}}+\sum_{k:\,q_k>p_1}C_k(p_1),$$

    where

    $$C_k(p_1)=\int_{a_k}^{b_k}\left[1-\frac{2}{\pi}\arcsin\sqrt{\frac{q_k^2-p_1^2}{\eta(r)^2-p_1^2}}\right]\frac{dr}{r},\qquad 0<C_k(p_1)<\ln\frac{b_k}{a_k}.$$

    Each $C_k(p_1)$ depends only on $q_k$ and $N_k$. Thus the data determine every visible slowness value $p$, but the radius $r_p$ at which it occurs beneath a waveguide is fixed only after the waveguide parameters $(q_k,N_k)$ are chosen. The naive Herglotz–Wiechert depth places every such turning point too shallow, and the error is less than $\sum_k\ln(b_k/a_k)$.

## Depends on

- [Herglotz–Wiechert seismic velocity Abel inversion](herglotz-wiechert-seismic-abel-inversion.md)
- [Snell's law from stationary travel time](../../solid-earth-geophysics/seismic-travel-times-and-snell-s-law/snell-from-stationary.md)

## Proof depends on

- [Herglotz–Wiechert seismic velocity Abel inversion](herglotz-wiechert-seismic-abel-inversion.md)

## Sources

- M. L. Gerver and V. M. Markushevich, Determination of a seismic wave velocity from the travel-time curve, *Geophysical Journal of the Royal Astronomical Society* 11 (1966), pp. 165–173, [DOI:10.1111/j.1365-246x.1966.tb03498.x](https://doi.org/10.1111/j.1365-246x.1966.tb03498.x), §3 (waveguide non-uniqueness and the bound $0<C_k(p_1)<\ln(b_k/a_k)$ in item 3), and credited for items 1 and 2 as presented in K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002), §9.4.1, pp. 414–423, and §9.4.2, pp. 423–429 (not read; unverified).
- M. L. Gerver and V. M. Markushevich, On the characteristic properties of travel-time curves, *Geophysical Journal of the Royal Astronomical Society* 13 (1967), pp. 241–246, [DOI:10.1111/j.1365-246x.1967.tb02158.x](https://doi.org/10.1111/j.1365-246x.1967.tb02158.x), §2 (properties of the delay-time jump and the bound $0<C_k(p_1)<\ln(b_k/a_k)$ in item 3) (not read; unverified).
- K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002), §9.4.1, pp. 414–423, for item 1, and §9.4.2, pp. 423–429, for items 2 and 3 (not read; unverified).
