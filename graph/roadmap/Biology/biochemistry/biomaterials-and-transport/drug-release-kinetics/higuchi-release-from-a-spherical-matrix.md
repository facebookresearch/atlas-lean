# Higuchi release from a spherical matrix

Under Higuchi's spherical pseudo-steady-state moving-front model for a sphere of radius $a$ with loading $A > C_s > 0$, both the released fraction $M_t / M_\infty$ and the elapsed time $t$ are given explicitly in terms of the dimensionless undissolved core radius $R / a$ and $q = C_s / A$, simplifying in the high-loading $q \to 0^+$ limit.

**Setting.** Work in the spherical matrix case of the [Higuchi pseudo-steady-state moving-front release model](higuchi-moving-front-release-model.md) with sphere radius $a > 0$, loading $A > C_s > 0$, $q = C_s / A \in (0, 1)$, diffusivity $D > 0$, total initial drug $M_\infty = \frac{4}{3}\pi a^3 A$, and receding core radius $R : [0, T] \to (0, a]$ continuous on $[0, T]$ and continuously differentiable on $(0, T]$, with $R(0) = a$, $M_{\mathrm{rem}}(0) = M_\infty$, and $0 < R(t) < a$ for $t \in (0, T]$.

**Theorem.**

1. *Finite-loading released fraction.* For every $t \in (0, T]$ with $u = R(t)/a \in (0, 1)$,

    $$
    \frac{M_t}{M_\infty} = 1 - u^3 + \frac{q}{2}\big(2 u^3 - u^2 - u\big).
    $$

2. *Finite-loading time–radius relation.* For every $t \in (0, T]$ with $u = R(t)/a \in (0, 1)$,

    $$
    \frac{6 C_s D t}{A a^2} = 2 u^3 - 3 u^2 + 1 - q\big(2 u^3 - 4 u^2 + u + 1 + \ln u\big).
    $$

3. *High-loading reduction ($q \to 0^+$).* For each fixed $u = R/a \in (0, 1)$, sending $q = C_s / A \to 0^+$ in the right-hand sides of parts 1 and 2 gives the source's high-loading ($A \gg C_s$) limits

    $$
    \lim_{q \to 0^+} \left(1 - u^3 + \frac{q}{2}(2 u^3 - u^2 - u)\right) = 1 - u^3,
    $$

    $$
    \lim_{q \to 0^+} \Big(2 u^3 - 3 u^2 + 1 - q\big(2 u^3 - 4 u^2 + u + 1 + \ln u\big)\Big) = 2 u^3 - 3 u^2 + 1.
    $$

## Depends on

- [Higuchi pseudo-steady-state moving-front release model](higuchi-moving-front-release-model.md)

## Proof depends on

- [Higuchi pseudo-steady-state moving-front release model](higuchi-moving-front-release-model.md)

## Sources

- C. Mircioiu, V. Voicu, V. Anuta, A. Tudose, C. Celia, D. Paolino, M. Fresta, R. Sandulovici and I. Mircioiu, "Mathematical Modeling of Release Kinetics from Supramolecular Drug Delivery Systems", *Pharmaceutics* 11(3) (2019), 140, <https://doi.org/10.3390/pharmaceutics11030140> (PMC6471682): section "3.1.3. Release from a Spherical Matrix", Eqs. (30)–(32) (finite-loading spherical profile, released fraction, and time–radius relation) and Eqs. (33)–(34) ($A \gg C_s$ reduction).
- Y.-S. Lin and R.-Y. Tsay, "Drug Release from a Spherical Matrix: Theoretical Analysis for a Finite Dissolution Rate Affected by Geometric Shape of Dispersed Drugs", *Pharmaceutics* 12(6) (2020), 582, <https://doi.org/10.3390/pharmaceutics12060582> (PMC7357057): section "2.5. Higuchi’s Model", Eqs. (13)–(14).
