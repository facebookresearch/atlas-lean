# Clairaut's differential equation and the Radau–Darwin moment-of-inertia theorem

Moritz (1990, Ch. 2, eq. (2-114), Sec. 2.6, eqs. (2-121) to (2-136), pp. 46-48, and Sec. 2.7, eqs. (2-137) to (2-154), pp. 49-51) and Heiskanen and Moritz (1967, Sec. 9-4, eq. (9-15), p. 340) state that, in first-order hydrostatic theory, the flattening of the level surfaces of a rotating stratified planet obeys Clairaut's equation, and that Radau's transformation of it yields an exact first-order formula, and the Darwin–Radau approximation, for the polar moment of inertia in terms of the surface flattening and the rotation parameter.

Let a planet of mass $M$ and mean radius $R$ rotate rigidly with angular velocity $\omega\ne0$ in hydrostatic equilibrium, with density constant on each level surface of the effective potential. Label level surfaces by their mean radius $s\in[0,R]$ and let $\rho:[0,R]\to[0,\infty)$ be the density, assumed piecewise continuous and non-increasing with $\rho(0)\gt0$. Put $m=\omega^2R^3/(GM)$ and

$$
\bar\rho(s) = \frac{3}{s^3}\int_0^s\rho(t)\,t^2\,dt, \qquad 0 \lt s \le R.
$$

To first order in $m$, the level surface of mean radius $s$ is

$$
r(s,\theta) = s\left[1 - \frac{2}{3}\varepsilon(s)P_2(\cos\theta)\right], \qquad P_2(t) = \frac{3t^2-1}{2},
$$

where $\theta$ is the co-latitude and $\varepsilon(s)$ is the flattening of that surface. Moritz (1990, Ch. 2), crediting Clairaut (1743), Radau (1885) and Darwin (1899), states the following.

1. (Clairaut's equation; Moritz 1990, eq. (2-114), and Heiskanen and Moritz 1967, Sec. 9-4, eq. (9-15).) The function $\varepsilon$ is continuously differentiable on $(0,R]$, twice differentiable wherever $\rho$ is continuous, bounded near $s=0$ with $s\varepsilon'(s)\to0$ as $s\to0$, and satisfies

    $$
    s^2\varepsilon''(s) + 6\frac{\rho(s)}{\bar\rho(s)}\bigl(s\varepsilon'(s) + \varepsilon(s)\bigr) - 6\varepsilon(s) = 0,
    $$

    together with the surface condition

    $$
    R\varepsilon'(R) + 2\varepsilon(R) = \frac{5}{2}m,
    $$

    and these conditions determine $\varepsilon$ uniquely.

2. (Radau's equation; Moritz 1990, Sec. 2.6.) The logarithmic derivative $\eta(s)=s\varepsilon'(s)/\varepsilon(s)$ satisfies $\eta(s)\to0$ as $s\to0$ and

    $$
    s\eta'(s) + \eta(s)^2 - \eta(s) - 6 + 6\frac{\rho(s)}{\bar\rho(s)}\bigl(\eta(s)+1\bigr) = 0,
    $$

    and $0\le\eta(s)\le3$ on $(0,R]$. Consequently $\varepsilon$ is positive and non-decreasing, and the surface flattening $f=\varepsilon(R)$ satisfies $f=5m/(2(\eta_R+2))$ with $\eta_R=\eta(R)$.

3. (Radau's identity; Moritz 1990, Secs. 2.6 and 2.7.) For $0\lt{s}\le{R}$,

    $$
    \frac{d}{ds}\Bigl(\bar\rho(s)\,s^5\sqrt{1+\eta(s)}\Bigr) = 5\,\bar\rho(s)\,s^4\,\psi\bigl(\eta(s)\bigr), \qquad \psi(\eta) = \frac{1 + \frac{1}{2}\eta - \frac{1}{10}\eta^2}{\sqrt{1+\eta}},
    $$

    where $\psi(0)=1$ and $|\psi(\eta)-1|\lt10^{-3}$ for $0\le\eta\le3/5$.

4. (Radau–Darwin theorem; Moritz 1990, Sec. 2.7.) Let $C=\tfrac{8\pi}{3}\int_0^R\rho(s)s^4\,ds$ be the polar moment of inertia to zeroth order in $m$. Then

    $$
    \frac{C}{MR^2} = \frac{2}{3}\left[1 - \frac{2}{5\bar\psi}\sqrt{1+\eta_R}\right], \qquad \bar\psi = \frac{\int_0^R\bar\rho(s)s^4\psi(\eta(s))\,ds}{\int_0^R\bar\rho(s)s^4\,ds}, \qquad \eta_R = \frac{5m}{2f} - 2.
    $$

    If $0\le\eta(s)\le3/5$ on $(0,R]$, then $|\bar\psi-1|\lt10^{-3}$, and replacing $\bar\psi$ by $1$ gives the Darwin–Radau formula

    $$
    \frac{C}{MR^2} \approx \frac{2}{3}\left[1 - \frac{2}{5}\sqrt{\frac{5m}{2f} - 1}\right].
    $$

    For a homogeneous planet, $\eta\equiv0$, so $f=5m/4$ and $C/(MR^2)=2/5$.

## Expansion

Following Moritz (1990, Ch. 2, Secs. 2.6 and 2.7), break this node into planned pages for:

- the first-order theory of the level surfaces of a rotating stratified body: the internal potential expanded to first order in $m$, giving Clairaut's integro-differential equation for $\varepsilon$ and its differentiated form (proof prerequisite for item 1);
- existence and uniqueness for Clairaut's linear second-order equation, with its regular singular point at $s=0$ and the surface condition (proof prerequisite for item 1);
- the substitution $\eta=s\varepsilon'/\varepsilon$ and the comparison argument giving $0\le\eta\le3$ for non-increasing density (proof prerequisite for item 2);
- the identity $\bar\rho'(s)=3(\rho(s)-\bar\rho(s))/s$ and the bound on $\psi$ over $[0,3/5]$ (proof prerequisites for item 3);
- the integration of Radau's identity over $[0,R]$, with $\int_0^R\bar\rho(s)s^4\,ds$ written in terms of $M$, $R$ and $C$ (proof prerequisite for item 4).

## Depends on

None.

## Proof depends on

None.

## Sources

- A. C. Clairaut, *Théorie de la figure de la terre, tirée des principes de l'hydrostatique*, Durand, Paris, 1743, credited through H. Moritz, *The Figure of the Earth: Theoretical Geodesy and the Earth's Interior*, Wichmann, Karlsruhe, 1990, Ch. 2, eq. (2-114), and W. A. Heiskanen and H. Moritz, *Physical Geodesy*, W. H. Freeman, San Francisco, 1967, Sec. 9-4, eq. (9-15), p. 340 (not read; unverified).
- R. Radau, Sur la loi des densités à l'intérieur de la Terre, *Comptes Rendus de l'Académie des Sciences de Paris* 100 (1885), credited through H. Moritz, *The Figure of the Earth: Theoretical Geodesy and the Earth's Interior*, Wichmann, Karlsruhe, 1990, Sec. 2.6 ("Radau's Transformation"), eqs. (2-121) to (2-136) and Table 2.1, pp. 46-48 (not read; unverified).
- G. H. Darwin, The theory of the figure of the earth carried to the second order of small quantities, *Monthly Notices of the Royal Astronomical Society* 60 (1899), pp. 82-124, [DOI:10.1093/mnras/60.2.82](https://doi.org/10.1093/mnras/60.2.82), credited through H. Moritz, *The Figure of the Earth: Theoretical Geodesy and the Earth's Interior*, Wichmann, Karlsruhe, 1990, Sec. 2.7 ("Moments of Inertia"), eqs. (2-137) to (2-154), pp. 49-51 (not read; unverified).
