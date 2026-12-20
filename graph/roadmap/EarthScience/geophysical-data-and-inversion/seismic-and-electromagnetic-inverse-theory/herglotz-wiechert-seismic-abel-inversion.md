# Herglotz–Wiechert seismic velocity Abel inversion

In a spherically symmetric Earth without low-velocity zones, the travel-time curve determines the seismic velocity as a function of radius uniquely through an explicit Abel-type integral.

Let the Earth be the ball of radius $R>0$ and let $0<r_0<R$. Let $v:[r_0,R]\to(0,\infty)$ be the wave speed of one body-wave type, a function of radius only, and define the modified slowness $\eta(r)=r/v(r)$. Assume $\eta\in C^1([r_0,R])$ and $\eta'(r)>0$ for all $r\in[r_0,R]$ (no low-velocity zone).

By Snell's law in spherical geometry, a ray leaving a surface source with take-off angle $i_0$ has the constant ray parameter $p=R\sin i_0/v(R)$. For $p\in(\eta(r_0),\eta(R))$ the ray turns at the unique radius $r_p\in(r_0,R)$ with $\eta(r_p)=p$ and returns to the surface at epicentral distance (in radians) and travel time

$$\Delta(p)=2\int_{r_p}^{R}\frac{p\,dr}{r\sqrt{\eta(r)^2-p^2}},\qquad T(p)=2\int_{r_p}^{R}\frac{\eta(r)^2\,dr}{r\sqrt{\eta(r)^2-p^2}}.$$

Then:

1. (Benndorf relation) Along the travel-time curve, $dT=p\,d\Delta$, so wherever $\Delta$ is a strictly monotone function of $p$ the ray parameter is recovered from the data as $p=dT/d\Delta$.

2. (Inversion in the ray parameter) For every $p_1\in(\eta(r_0),\eta(R))$,

    $$\ln\frac{R}{r_{p_1}}=\frac{1}{\pi}\int_{p_1}^{\eta(R)}\frac{\Delta(p)\,dp}{\sqrt{p^2-p_1^2}},\qquad v(r_{p_1})=\frac{r_{p_1}}{p_1}.$$

3. (Herglotz–Wiechert form) If in addition $\Delta$ is strictly decreasing and $C^1$ on $(\eta(r_0),\eta(R))$ with $\Delta(p)\to0$ as $p\to\eta(R)$, let $p(\Delta)$ denote its inverse. Then for every $\Delta_1$ in the range of $\Delta$, with $p_1=p(\Delta_1)$,

    $$\ln\frac{R}{r_{p_1}}=\frac{1}{\pi}\int_{0}^{\Delta_1}\cosh^{-1}\!\left(\frac{p(\Delta)}{p_1}\right)d\Delta.$$

    Consequently the travel-time curve $T(\Delta)$ determines $v$ uniquely on $[r_0,R]$.

## Depends on

- [Snell's law from stationary travel time](../../solid-earth-geophysics/seismic-travel-times-and-snell-s-law/snell-from-stationary.md)

## Proof depends on

- [Snell's law from stationary travel time](../../solid-earth-geophysics/seismic-travel-times-and-snell-s-law/snell-from-stationary.md)

## Sources

- G. Herglotz, Über das Benndorfsche Problem der Fortpflanzungsgeschwindigkeit der Erdbebenstrahlen, *Physikalische Zeitschrift* 8 (1907), pp. 145–147, credited for items 2 and 3, as presented in K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002), §9.4.1 and Box 9.3, pp. 414–423 (not read; unverified).
- E. Wiechert and K. Zoeppritz, Über Erdbebenwellen, *Nachrichten von der Königlichen Gesellschaft der Wissenschaften zu Göttingen, Mathematisch-Physikalische Klasse* (1907), pp. 415–549, credited for items 2 and 3, as presented in K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002), §9.4.1 and Box 9.3, pp. 414–423 (not read; unverified).
- K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002), §9.3, pp. 407–413, for item 1, and §9.4.1 with Box 9.3, pp. 414–423, for items 2 and 3 (not read; unverified).
