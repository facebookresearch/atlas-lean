# Matsuno–Gill tropical response theorem

In the damped long-wave equatorial shallow-water model, steady heating that is symmetric about the equator produces an exact response made of a Kelvin wave decaying eastward and an $n=1$ Rossby wave decaying westward three times faster.

## Statement

Work on the equatorial $\beta$-plane with gravity-wave speed $c>0$, in Gill's units: length $(c/(2\beta))^{1/2}$, time $(2\beta c)^{-1/2}$. Let $\varepsilon>0$ be the common rate of Rayleigh friction and Newtonian cooling, and let $F:\mathbb{R}\to\mathbb{R}$ be continuous with compact support in $[-L,L]$. The steady long-wave equations for the zonal velocity $u$, meridional velocity $v$ and pressure $p$ forced by the heating $Q(x,y)=F(x)e^{-y^2/4}$ are

$$
\begin{aligned}
\varepsilon u-\tfrac12 y v&=-\partial_x p,\\
\tfrac12 y u&=-\partial_y p,\\
\varepsilon p+\partial_x u+\partial_y v&=-Q,
\end{aligned}
$$

with vertical velocity $w=\varepsilon p+Q$. Define

$$
q_0(x)=-\int_{-\infty}^{x}e^{-\varepsilon(x-x')}F(x')\,dx',\qquad q_2(x)=-\int_{x}^{\infty}e^{-3\varepsilon(x'-x)}F(x')\,dx'.
$$

Then the fields

$$
\begin{aligned}
u&=\tfrac12 q_0(x)e^{-y^2/4}+\tfrac12 q_2(x)(y^2-3)e^{-y^2/4},\\
p&=\tfrac12 q_0(x)e^{-y^2/4}+\tfrac12 q_2(x)(y^2+1)e^{-y^2/4},\\
v&=\left(F(x)+4\varepsilon q_2(x)\right)y\,e^{-y^2/4},
\end{aligned}
$$

form the unique solution that is bounded and decays as $|x|\to\infty$. The $q_0$ part is a Kelvin wave ($v=0$, $u=p$) satisfying $\varepsilon q_0+q_0'=-F$; the $q_2$ part is the gravest symmetric Rossby wave satisfying $3\varepsilon q_2-q_2'=-F$. Consequently, for $x>L$ only the Kelvin response is present and it decays like $e^{-\varepsilon x}$, while for $x<-L$ only the Rossby response is present and it decays like $e^{3\varepsilon x}$: the Kelvin tongue east of the heating extends three times farther than the Rossby gyres to the west. For $F\ge 0$ the low-level flow converges into the heating, with easterlies to the east, westerlies along the equator to the west, and a pair of cyclonic gyres straddling the equator west of the heating.

## Depends on

- [f-plane and beta-plane shallow water equations](../rotating-shallow-water-waves/f-plane-and-beta-plane-shallow-water-equations.md)
- [Equatorial beta-plane Kelvin and Matsuno waves](../rotating-shallow-water-waves/equatorial-beta-plane-kelvin-and-matsuno-waves.md)

## Proof depends on

- [Equatorial beta-plane Kelvin and Matsuno waves](../rotating-shallow-water-waves/equatorial-beta-plane-kelvin-and-matsuno-waves.md)

## Sources

- A. E. Gill, Some simple solutions for heat-induced tropical circulation, Quarterly Journal of the Royal Meteorological Society 106 (1980).
- T. Matsuno, Quasi-geostrophic motions in the equatorial area, Journal of the Meteorological Society of Japan 44 (1966).
- A. E. Gill, Atmosphere–Ocean Dynamics, Academic Press, 1982.
