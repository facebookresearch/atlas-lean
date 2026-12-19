# Milankovitch–Berger insolation theorem

On a Keplerian orbit, the annual-mean insolation at every latitude scales with eccentricity as $(1-e^2)^{-1/2}$ and does not depend on the longitude of perihelion. The whole planet receives equal energy over equal arcs of true longitude, so the astronomical summer and winter half-years deliver equal global totals despite their unequal lengths.

A spherical planet of radius $R$ follows a Keplerian ellipse of semimajor axis $a$, eccentricity $e\in[0,1)$ and period $T_{\mathrm{yr}}$ around a star whose flux at distance $a$ is $S_0$. The obliquity is $\varepsilon$, and the longitude of perihelion, measured from the vernal equinox, is $\varpi$. Let $\lambda$ be the true longitude. The distance $r$ and solar declination $\delta$ satisfy

$$
r=\frac{a(1-e^2)}{1+e\cos(\lambda-\varpi)},\qquad \sin\delta=\sin\varepsilon\,\sin\lambda.
$$

The daily-mean top-of-atmosphere insolation at latitude $\varphi$ is

$$
Q_{\mathrm{day}}(\varphi,\lambda)=\frac{S_0}{\pi}\Big(\frac{a}{r}\Big)^2\Psi(\varphi,\lambda),\qquad \Psi=h_0\sin\varphi\sin\delta+\cos\varphi\cos\delta\sin h_0,
$$

where $h_0\in[0,\pi]$ is the sunset hour angle, given by $\cos h_0=-\tan\varphi\tan\delta$ and clipped to $0$ or $\pi$ in polar night or polar day. Kepler's second law gives $r^2\,d\lambda/dt=2\pi a^2\sqrt{1-e^2}/T_{\mathrm{yr}}$.

1. (Annual mean.) For every latitude $\varphi$,

    $$
    \bar Q(\varphi)=\frac{1}{T_{\mathrm{yr}}}\int_0^{T_{\mathrm{yr}}}Q_{\mathrm{day}}\,dt=\frac{S_0}{2\pi^2\sqrt{1-e^2}}\int_0^{2\pi}\Psi(\varphi,\lambda)\,d\lambda.
    $$

    This depends on the orbit only through $(1-e^2)^{-1/2}$ and $\varepsilon$, and not on $\varpi$.

2. (Equal energy over equal arcs.) For any arc $\lambda_1\le\lambda\le\lambda_2$, the total energy intercepted by the planet is

    $$
    E(\lambda_1,\lambda_2)=\frac{\pi R^2S_0T_{\mathrm{yr}}}{2\pi\sqrt{1-e^2}}\,(\lambda_2-\lambda_1),
    $$

    which is independent of $\varpi$ and of where the arc lies on the orbit. In particular, the astronomical summer ($0\le\lambda\le\pi$) and winter ($\pi\le\lambda\le2\pi$) half-years deliver equal global totals for every $e$ and $\varpi$, even though their durations differ when $e\sin\varpi\neq0$.

3. (Caloric half-years at a latitude.) The total insolation received at latitude $\varphi$ during the astronomical summer half-year,

    $$
    W_{\mathrm{s}}(\varphi)=\frac{S_0T_{\mathrm{yr}}}{2\pi^2\sqrt{1-e^2}}\int_0^{\pi}\Psi(\varphi,\lambda)\,d\lambda,
    $$

    is independent of $\varpi$. It equals the total that latitude $-\varphi$ receives during the astronomical winter half-year, because $\Psi(\varphi,\lambda+\pi)=\Psi(-\varphi,\lambda)$. Precession therefore redistributes insolation within the seasons, through the daily intensity and the season lengths, but not between the half-year totals.

## Depends on

- [Global mean solar input is a quarter of the solar constant](../global-mean-solar-input/global-mean-solar-input-eq.md)

## Proof depends on

- [Global mean solar input is a quarter of the solar constant](../global-mean-solar-input/global-mean-solar-input-eq.md)

## Sources

- M. Milankovitch, *Kanon der Erdbestrahlung und seine Anwendung auf das Eiszeitenproblem*, Königlich Serbische Akademie, Special Publications 133, Belgrade, 1941, at the chapters on the annual insolation and on the caloric half-years, for items 1-3 (not read; unverified).
- A. L. Berger, Long-term variations of daily insolation and Quaternary climatic changes, *Journal of the Atmospheric Sciences* 35 (1978), no. 12, pp. 2362-2367, [DOI:10.1175/1520-0469(1978)035<2362:ltvodi>2.0.co;2](https://doi.org/10.1175/1520-0469(1978)035<2362:ltvodi>2.0.co;2), at the second part of the note, on the computation of daily insolation, for the daily-insolation formula in the preamble (not read; unverified).
