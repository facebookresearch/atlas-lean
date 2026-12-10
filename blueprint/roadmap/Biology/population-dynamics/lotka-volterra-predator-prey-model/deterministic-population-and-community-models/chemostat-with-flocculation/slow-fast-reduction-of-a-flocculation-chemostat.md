# Slow-fast reduction of a flocculation chemostat

This page concerns a chemostat in which one species lives as isolated individuals and as flocs, and flocculation and deflocculation are much faster than growth. It asks how the solutions behave when the ratio of the two time scales tends to zero, and which two-variable model describes the slow dynamics.

**Model.** In a chemostat with dilution rate $D$ and input substrate $S_{in}$, with substrate concentration $S$, a species is present as isolated individuals $u$ (growth $f(S)$, removal $D_0$) and as flocs $v$ (growth $g(S)$, removal $D_1$). Isolated individuals aggregate at rate $a(u+v)u$ and flocs split at rate $bv$, where $a$ and $b$ are positive constants; with flocculation fast relative to growth (rates $a/\varepsilon$, $b/\varepsilon$, where $\varepsilon > 0$ is a small parameter),

$$\dot S = D(S_{in} - S) - f(S)u - g(S)v, \quad \dot u = (f(S) - D_0)u - \tfrac{a}{\varepsilon}(u+v)u + \tfrac{b}{\varepsilon}v, \quad \dot v = (g(S) - D_1)v + \tfrac{a}{\varepsilon}(u+v)u - \tfrac{b}{\varepsilon}v.$$

The solution of this model with initial condition $(S(0),u(0),v(0)) = (S_0,u_0,v_0)$ is written $(S,u,v)$.

**Reduced chemostat.** The reduced chemostat is the system

$$\dot S = D(S_{in} - S) - \mu(S,x)x, \qquad \dot x = (\mu(S,x) - d(x))x, \qquad \mu(S,x) = \frac{bf(S) + axg(S)}{b+ax}, \quad d(x) = \frac{bD_0 + axD_1}{b+ax},$$

where $\mu$ is the per-capita growth function and $d$ is the apparent removal rate of the total biomass. The times $T > 0$ and $t_0$ with $0 < t_0 < T$ are fixed and independent of $\varepsilon$, and $o(1)$ denotes a quantity that tends to $0$ as $\varepsilon \to 0$.

**Theorem.** Let $x = u + v$ and $p(x) = b/(b+ax)$. For $S_0 \ge 0$, $u_0 > 0$, $v_0 \ge 0$, as $\varepsilon \to 0$ the solution satisfies $S = \overline{S} + o(1)$ and $x = \overline{x} + o(1)$ uniformly on $[0,T]$, and $u = p(\overline{x})\overline{x} + o(1)$, $v = (1-p(\overline{x}))\overline{x} + o(1)$ uniformly on $[t_0,T]$ for any $t_0 > 0$, where $(\overline{S},\overline{x})$ solves the reduced chemostat with $\overline S(0) = S_0$, $\overline x(0) = u_0 + v_0$. If $(\overline S,\overline x)$ converges to an asymptotically stable equilibrium, these approximations hold with $T=+\infty$. Both the growth function and the apparent removal rate are density dependent.

## Expansion

The fast subsystem conserves $x = u+v$ and relaxes to the slow invariant curve $a(u+v)u = bv$, i.e. $u = p(x)x$; Tikhonov's theorem gives the approximation away from an initial layer. On this slow curve the population behaves as one species whose per-capita growth $\mu(S,x)$ and removal $d(x)$ interpolate between isolated and flocculated values according to the floc fraction $1 - p(x)$.

## Sources

- Radhouene Fekih-Salem, Jérôme Harmand, C. Lobry, Alain Rapaport and Tewfik Sari, "Extensions of the chemostat model with flocculation", arXiv:1106.6038 (2011), Section 3, Theorem 3.1, <https://doi.org/10.48550/arXiv.1106.6038>.
