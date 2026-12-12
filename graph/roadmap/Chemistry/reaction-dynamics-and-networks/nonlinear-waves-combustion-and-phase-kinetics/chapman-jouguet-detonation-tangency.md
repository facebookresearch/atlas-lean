# Chapman–Jouguet Detonation Tangency Theorem

For a steady planar detonation in a polytropic gas, burned states lie where the Rayleigh line meets the reactive Hugoniot; the minimal speed occurs at tangency, where the burned gas is exactly sonic relative to the wave.

Let the unburned and burned gases be polytropic with the same adiabatic exponent $\gamma>1$, specific internal energies $e_1(p,v) = pv/(\gamma-1)$ and $e_2(p,v) = pv/(\gamma-1) - q$, where $p>0$ is pressure, $v>0$ specific volume and $q>0$ the heat of reaction per unit mass. A steady planar wave moving with speed $D>0$ into the quiescent state $(p_1,v_1)$, $u_1=0$, connects it to a burned state $(p_2,v_2,u_2)$ if and only if mass, momentum and energy are conserved across it. Writing $m = D/v_1$ for the mass flux, this holds if and only if $(p_2,v_2)$ lies on both the Rayleigh line and the reactive Hugoniot curve,

$$
p - p_1 = m^2 (v_1 - v), \qquad e_2(p,v) - e_1(p_1,v_1) = \tfrac12 (p + p_1)(v_1 - v),
$$

with $u_2 = D(1 - v_2/v_1)$. A detonation is such a state with $v_2<v_1$ and $p_2>p_1$.

(i) There is $D_{CJ}>0$ such that detonation states exist if and only if $D \ge D_{CJ}$: for $D>D_{CJ}$ there are exactly two (strong, with smaller $v_2$, and weak), and for $D=D_{CJ}$ exactly one, the Chapman–Jouguet point, at which the Rayleigh line is tangent to the Hugoniot. Explicitly, with $c_1 = \sqrt{\gamma p_1 v_1}$ and $\mathcal{Q} = (\gamma^2-1)q/(2c_1^2)$,

$$
\frac{D_{CJ}}{c_1} = \sqrt{1+\mathcal{Q}} + \sqrt{\mathcal{Q}} .
$$

(ii) At the Chapman–Jouguet point the burned gas is sonic relative to the wave:

$$
D - u_2 = c_2, \qquad c_2 = \sqrt{\gamma p_2 v_2},
$$

the strong point is subsonic ($D - u_2 < c_2$) and the weak point supersonic ($D - u_2 > c_2$) relative to the wave.

(iii) The specific entropy $s$ of the burned gas restricted to the Rayleigh line has a stationary point at the Chapman–Jouguet point, and $s$ restricted to the detonation branch of the Hugoniot attains its minimum there.

## Context

The Chapman–Jouguet condition predicts the propagation speed of self-sustained gaseous detonations from thermodynamics alone, and it agrees with measured detonation velocities to within a few percent. It is the starting point of detonation physics and of explosive performance estimates.

## Depends on

None.

## Proof depends on

None.

## Expansion

The Rankine–Hugoniot equations reduce to the stated pair by eliminating velocities, and for the polytropic law the Hugoniot is a branch of a rectangular hyperbola in the $(v,p)$ plane, convex and decreasing on the detonation side. Intersections with the Rayleigh line are roots of a quadratic in $v$; its discriminant vanishes exactly at $D = D_{CJ}$, which yields the closed form for $D_{CJ}$ and the tangency. Differentiating the Hugoniot relation along the curve gives $T\,ds = \tfrac12 (v_1 - v)^2\, d\!\left(\frac{p-p_1}{v_1-v}\right)$, so $ds=0$ exactly where the chord slope is stationary, i.e. at tangency; comparing the tangent slope $-m^2$ with the isentrope slope $-\gamma p/v$ gives $m v_2 = c_2$, which is the sonic condition since $D - u_2 = m v_2$. Prerequisites are the polytropic thermodynamics with $T\,ds = de + p\,dv$, convexity of the Hugoniot branch, and the elementary root analysis of the quadratic.

## Sources

- [R. Courant and K. O. Friedrichs, Supersonic Flow and Shock Waves, Springer (1976 reprint of 1948), Ch. III.E](https://doi.org/10.1007/978-1-4684-9364-1)
- [D. L. Chapman, On the rate of explosion in gases, Phil. Mag. 47 (1899) 90–104](https://doi.org/10.1080/14786449908621243)
