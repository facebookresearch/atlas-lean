# E-folds of quadratic slow-roll inflation

For the potential $V = \tfrac12 m^2\varphi^2$ the slow-roll field falls linearly in time, inflation ends at $\varphi^2 = 1/(4\pi G)$, and starting from $\varphi_i$ it produces $N = 2\pi G\varphi_i^2 - \tfrac12$ e-folds, so sixty e-folds need $\varphi_i \approx 3.1$ Planck masses.

Let $G > 0$, $m > 0$ and $V(\varphi) = \tfrac12 m^2 \varphi^2$. Consider the slow-roll system of a [flat scalar-field cosmology](slow-roll-scalar-field-cosmology.md),

$$
H^2 = \frac{8\pi G}{3} V(\varphi), \qquad 3H\dot\varphi = -V'(\varphi), \qquad H > 0 ,
$$

with initial value $\varphi(0) = \varphi_i > 0$.

1. The solution is $\varphi(t) = \varphi_i - \dfrac{m}{\sqrt{12\pi G}}\, t$ while $\varphi > 0$, and $H(t) = m\sqrt{4\pi G/3}\; \varphi(t)$.
2. $\epsilon_V(\varphi) = \dfrac{1}{4\pi G\varphi^2}$, so the slow-roll accelerating condition $\epsilon_V < 1$ holds exactly while $\varphi > \varphi_e = (4\pi G)^{-1/2}$.
3. For $\varphi_i > \varphi_e$, the number of e-folds from $\varphi_i$ to $\varphi_e$ is

    $$
    N = \ln\frac{a(t_e)}{a(0)} = 2\pi G\big(\varphi_i^2 - \varphi_e^2\big) = 2\pi G \varphi_i^2 - \frac12 ,
    $$

    reached at $t_e = \sqrt{12\pi G}\, (\varphi_i - \varphi_e)/m$.

4. $N \ge N_0$ if and only if $\varphi_i \ge \sqrt{(N_0 + \tfrac12)/(2\pi G)}$; for $N_0 = 60$ this is $\varphi_i \ge 3.10\, G^{-1/2}$ to three significant figures. The result does not depend on $m$, which sets only the time scale and the Hubble rate.

These formulas hold for the slow-roll system; for the full field equations they are leading-order approximations, accurate when $\varphi_i \gg \varphi_e$.

## Depends on

- [Slow-roll scalar field cosmology](slow-roll-scalar-field-cosmology.md): the slow-roll system and the parameter $\epsilon_V$

## Proof depends on

- [Slow-roll scalar field cosmology](slow-roll-scalar-field-cosmology.md): the e-fold integral $N = 8\pi G \int V/V'\, d\varphi$

## Expansion

Part 1: $H = m\varphi\sqrt{4\pi G/3}$ for $\varphi > 0$, so $\dot\varphi = -m^2\varphi/(3H) = -m/\sqrt{12\pi G}$, a constant. Part 2: $V'/V = 2/\varphi$. Part 3: $V/V' = \varphi/2$ and $8\pi G \int_{\varphi_e}^{\varphi_i} \varphi/2 \, d\varphi = 2\pi G(\varphi_i^2 - \varphi_e^2)$. Part 4: solve for $\varphi_i$; $\sqrt{60.5/(2\pi)} = 3.103\ldots$. Subgoals: the explicit solution of the slow-roll system, the end-of-inflation criterion, and the integral.

## Sources

- A. D. Linde, "Chaotic inflation", *Physics Letters B* 129 (1983), 177–181. [doi:10.1016/0370-2693(83)90837-7](https://doi.org/10.1016/0370-2693%2883%2990837-7)
- L. Susskind, The Theoretical Minimum, Cosmology (Winter 2013), lecture 9, "Inflation". [lecture page](https://theoreticalminimum.com/courses/cosmology/2013/winter/lecture-9)
