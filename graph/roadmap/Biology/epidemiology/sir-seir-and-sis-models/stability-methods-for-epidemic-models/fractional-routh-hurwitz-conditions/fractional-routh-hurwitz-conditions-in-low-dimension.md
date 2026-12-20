# Fractional Routh–Hurwitz conditions in low dimension

**Setting.** Let $\alpha \in [0,1)$ and consider the condition

$$|\arg \lambda| > \frac{\alpha\pi}{2}. \tag{$\ast$}$$

Let $P(\lambda) = \lambda^n + a_1\lambda^{n-1} + \cdots + a_n$ have real coefficients. For $n = 3$ its discriminant is

$$D(P) = 18a_1a_2a_3 + (a_1a_2)^2 - 4a_3a_1^3 - 4a_2^3 - 27a_3^2.$$

**Proposition.** All roots of $P$ satisfy $(\ast)$ under the following conditions.

1. $n = 1$: iff $a_1 > 0$.
2. $n = 2$: iff the Routh–Hurwitz conditions $a_1 > 0$, $a_2 > 0$ hold, or $a_1 = 0 < a_2$, or

    $$a_1 < 0,\qquad 4a_2 > a_1^2,\qquad \Big|\tan^{-1}\frac{\sqrt{4a_2 - a_1^2}}{a_1}\Big| > \frac{\alpha\pi}{2}.$$

3. $n = 3$, $D(P) > 0$: iff the Routh–Hurwitz conditions $a_1 > 0$, $a_3 > 0$, $a_1a_2 > a_3$ hold.
4. $n = 3$, $D(P) < 0$: if $a_1 \ge 0$, $a_2 \ge 0$, $a_3 > 0$ and $\alpha < 2/3$, then $(\ast)$ holds.
5. $n = 3$, $D(P) < 0$: if $a_1 > 0$, $a_2 > 0$ and $a_1a_2 = a_3$, then $(\ast)$ holds for all $\alpha \in [0,1)$.
6. Any $n$: $a_n > 0$ is necessary.

## Remarks

The source's claims beyond the statement above. Ahmed and Elgazzar (2007), Section 2, on the Caputo system (1): an equilibrium is locally asymptotically stable when every eigenvalue λ of the Jacobian at it satisfies the condition of their Eq. (2) [4], [5]; for α=1 this is the Routh–Hurwitz criterion [7]; for α∈[0, 1) these conditions suffice but are not necessary; and, after Definition 1, for n=3 this gives D(f)>0 with all roots real, whereas D(f)<0 means exactly one real root together with a complex-conjugate pair.

## Sources

- E. Ahmed, A. S. Elgazzar, "On fractional order differential equations model for nonlocal epidemics", Physica A 379:607–614 (2007), Section 2, Eqs (2)–(8), Definition 1 and Proposition 1, <https://doi.org/10.1016/j.physa.2007.01.010>, PMCID PMC7125871. The case $a_1 = 0 < a_2$ of item 2 is not in the source.
