# Virotherapy model: global stability of A3

This page concerns the rescaled ratio-dependent model of oncolytic virus therapy of a tumour. It asks whether the interior coexistence equilibrium attracts all trajectories that start with both uninfected and infected cells present.

**Setting.** Let $X(t)$ and $Y(t)$ be the numbers of uninfected and virus-infected tumour cells. Both grow logistically with a shared carrying capacity $K$, and $r_1$ and $r_2$ are the maximum per capita growth rates of uninfected and infected cells. Infection follows a ratio-dependent (frequency-dependent) law with transmission rate $b$, and the virus kills infected cells at rate $a$:

$$\dot X = r_1 X\Bigl(1 - \frac{X + Y}{K}\Bigr) - \frac{b X Y}{X + Y}, \qquad \dot Y = r_2 Y\Bigl(1 - \frac{X + Y}{K}\Bigr) + \frac{b X Y}{X + Y} - a Y,$$

with $r_1, r_2, b, a, K > 0$ and $X(0), Y(0) > 0$. With $x = X/K$, $y = Y/K$, $\tau = r_1 t$ and $\beta = b/r_1$, $\gamma = r_2/r_1$, $\delta = a/r_1$, and with $'$ denoting $d/d\tau$:

$$x' = x(1 - x - y) - \frac{\beta x y}{x + y}, \qquad y' = \gamma y(1 - x - y) + \frac{\beta x y}{x + y} - \delta y .$$

Let $\Omega = \{ x, y \ge 0,\ x + y \le 1 \}$, let the open positive quadrant be the set of points with $x > 0$ and $y > 0$, and let

$$A_3 = \bigl(k(\beta\gamma - \delta),\ k(\delta - \beta)\bigr), \qquad k = \frac{\beta - 1 + \gamma - \delta}{\beta(\gamma - 1)^2}.$$

**Proposition.** Suppose that $A_3 \in \Omega$ and $\beta > \delta$, that is, the node case $\delta < \beta$, $\beta\gamma < \delta$, $\beta + \gamma < 1 + \delta$ holds. Then it is globally asymptotically stable in the open positive quadrant.

## Sources

- A. S. Novozhilov, F. S. Berezovskaya, E. V. Koonin, G. P. Karev, "Mathematical modeling of tumor therapy with oncolytic viruses: regimes with complete tumor elimination within the framework of deterministic models", Biology Direct 1 (2006) 6, Proposition 4, <https://doi.org/10.1186/1745-6150-1-6> (PMC1403749).
