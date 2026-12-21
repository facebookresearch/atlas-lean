# Milankovitch–Berger insolation theorem

The claim is that the annual mean insolation at each latitude is independent of the longitude of perihelion. The two equinox-to-equinox half-years deliver equal global energy even when their durations differ. At each latitude the first half-year's total matches the second half-year's total at the opposite latitude.

Let a spherical planet of radius $R>0$ follow a Kepler ellipse with semimajor axis $a>0$, eccentricity $0\le e<1$ and period $T>0$. The flux $S_0$ at distance $a$, obliquity $\varepsilon$ and longitude of perihelion $\varpi$ are arbitrary real parameters. Measure angles in radians and longitudes from the vernal equinox, without reducing them modulo $2\pi$. At true longitude $\lambda$, define the distance, incident flux and solar declination by

$$
r(\lambda)=\frac{a(1-e^2)}{1+e\cos(\lambda-\varpi)},\qquad
F(\lambda)=S_0\left(\frac{a}{r(\lambda)}\right)^2,\qquad
\delta(\lambda)=\arcsin(\sin\varepsilon\sin\lambda).
$$

Let the longitude $L:\mathbb R\to\mathbb R$ be a strictly increasing bijection of time, with inverse $\tau$. Assume $L(T)=L(0)+2\pi$ and, for every real time $t$,

$$
L'(t)=\frac{2\pi a^2\sqrt{1-e^2}}{T\,r(L(t))^2}.
$$

At any latitude $p\in[-\pi/2,\pi/2]$, put $u=\sin p\sin\delta(\lambda)$ and $v=\cos p\cos\delta(\lambda)$. The sunset hour angle is

$$
h=\begin{cases}
0 & u\le -v,\\
\pi & u>-v\ \text{and}\ u\ge v,\\
\arccos(-u/v) & -v<u<v.
\end{cases}
$$

In particular, $h=0$ when the Sun stays on the horizon ($u=v=0$). Define the geometry factor and daily mean insolation at the top of the atmosphere by

$$
\Psi(p,\lambda)=hu+v\sin h,\qquad
Q(p,\lambda)=\frac{F(\lambda)}{\pi}\Psi(p,\lambda).
$$

The [global mean solar input](../global-mean-solar-input/global-mean-solar-input-eq.md) is the intercepted power divided by the sphere's area:

$$
M(\lambda)=\frac{F(\lambda)\pi R^2}{4\pi R^2}=\frac{F(\lambda)}4.
$$

For real longitudes $x\le y$, let $E$ be the total energy intercepted by the planet and $W$ the time integral of the daily mean at latitude $p$:

$$
E(x,y)=\int_{\tau(x)}^{\tau(y)} M(L(t))\,4\pi R^2\,dt,\qquad
W(p,x,y)=\int_{\tau(x)}^{\tau(y)} Q(p,L(t))\,dt.
$$

For every $\varphi\in[-\pi/2,\pi/2]$, the three claims are:

1. **Annual mean.** The mean over one year is independent of $\varpi$:

    $$
    \frac1T\int_0^T Q(\varphi,L(t))\,dt
    =\frac{S_0}{2\pi^2\sqrt{1-e^2}}\int_0^{2\pi}\Psi(\varphi,\lambda)\,d\lambda.
    $$

2. **Equal energy over equal arcs.** For all real $x\le y$,

    $$
    E(x,y)=\frac{\pi R^2 S_0 T}{2\pi\sqrt{1-e^2}}(y-x).
    $$

    In particular, $E(0,\pi)=E(\pi,2\pi)$. The durations satisfy

    $$
    e\sin\varpi\ne 0\quad\Longrightarrow\quad
    \tau(\pi)-\tau(0)\ne\tau(2\pi)-\tau(\pi).
    $$

    No inequality of durations is asserted when $e\sin\varpi=0$, in particular for a circular orbit.

3. **Half-year totals at opposite latitudes.** For every real $\lambda$, $\Psi(\varphi,\lambda+\pi)=\Psi(-\varphi,\lambda)$. The two totals are

    $$
    W(\varphi,0,\pi)
    =\frac{S_0 T}{2\pi^2\sqrt{1-e^2}}\int_0^\pi\Psi(\varphi,\lambda)\,d\lambda
    =W(-\varphi,\pi,2\pi).
    $$

## Sources

- ATLAS, `EarthScience.milankovitch_berger_insolation` in `WantedExt.EarthScience.MilankovitchBergerInsolationWanted` at `696b1189bef6`, for the target statement, including the polar convention and the condition on the durations. The following attributions are those of the roadmap at `e1a18a5b6c6a`, preamble and items 1–3.
- M. Milankovitch, *Kanon der Erdbestrahlung und seine Anwendung auf das Eiszeitenproblem*, Königlich Serbische Akademie, Special Publications 133, Belgrade, 1941, at the chapters on the annual insolation and on the caloric half-years, for items 1-3 (not read; unverified).
- A. L. Berger, Long-term variations of daily insolation and Quaternary climatic changes, *Journal of the Atmospheric Sciences* 35 (1978), no. 12, pp. 2362-2367, [DOI:10.1175/1520-0469(1978)035<2362:ltvodi>2.0.co;2](https://doi.org/10.1175/1520-0469(1978)035<2362:ltvodi>2.0.co;2), at the second part of the note, on the computation of daily insolation, for the daily-insolation formula in the preamble (not read; unverified).
