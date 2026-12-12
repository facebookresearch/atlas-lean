# Parker's transonic solar-wind critical-point theorem

A steady, spherically symmetric, isothermal outflow from a gravitating body has exactly one solution that starts subsonic at the base and becomes supersonic at large distance. It passes through the sonic critical point $r_c=GM/(2c^2)$, where the sound speed equals half the local escape speed, and accelerates without bound.

## Statement

Let $G$ be the gravitational constant, $M>0$ the mass of the central body, and $c>0$ the isothermal sound speed, so the pressure is $p=c^2\rho$. Consider steady, spherically symmetric flows $v(r)>0$ and $\rho(r)>0$ on $r>r_0>0$ satisfying:

$$
\frac{d}{dr}\big(\rho{v}r^2\big)=0,\qquad\rho{v}\frac{dv}{dr}=-c^2\frac{d\rho}{dr}-\frac{GM\rho}{r^2}.
$$

Define the critical radius $r_c=GM/(2c^2)$ and assume $r_0<r_c$. Then:

1. The velocity satisfies the equation below, and its smooth solutions are exactly the level sets of $H$:

$$
\Big(v-\frac{c^2}{v}\Big)\frac{dv}{dr}=\frac{2c^2}{r}-\frac{GM}{r^2},\qquad{H}(r,v)=\frac{v^2}{c^2}-\ln\frac{v^2}{c^2}-4\ln\frac{r}{r_c}-\frac{4r_c}{r}.
$$

2. The only singular point of the flow in the $(r,v)$ half-plane is the saddle $(r_c,c)$, where $H=-3$. The level set $H=-3$ consists of two smooth curves crossing transversally there.

3. Exactly one solution is subsonic on $r_0<r<r_c$, is smooth through $r=r_c$, and is supersonic on $r>r_c$. It is the accelerating branch of $H=-3$, with $dv/dr>0$ everywhere, and as $r\to\infty$:

$$
v(r)\sim2c\sqrt{\ln(r/r_c)},\qquad\rho(r)\to0,\qquad{p}(r)\to0.
$$

Every other solution is either subsonic everywhere (breezes), supersonic everywhere, or double-valued in $r$. Subsonic breezes tend to a nonzero pressure at infinity, which a vanishing interstellar pressure cannot balance.

## Remarks

The same analysis, with $M$ the planetary mass, governs isothermal hydrodynamic escape of a planetary atmosphere. A transonic escaping wind exists whenever the sonic radius $GM/(2c^2)$ lies above the base of the flow. The isothermal model gives the qualitative structure, while realistic coronae require energy input.

## Depends on

None.

## Proof depends on

None.

## Sources

- Parker, E. N. (1958). Dynamics of the interplanetary gas and magnetic fields. *Astrophysical Journal* 128.
