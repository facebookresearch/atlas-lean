# Virotherapy model: no closed orbits

This page concerns the rescaled ratio-dependent model of oncolytic virus therapy of a tumour. It asks whether the model can have periodic solutions, which would be closed trajectories in the phase plane.

**Setting.** Let $X(t)$ and $Y(t)$ be the numbers of uninfected and virus-infected tumour cells. Both grow logistically with a shared carrying capacity $K$, and $r_1$ and $r_2$ are the maximum per capita growth rates of uninfected and infected cells. Infection follows a ratio-dependent (frequency-dependent) law with transmission rate $b$, and the virus kills infected cells at rate $a$:

$$\dot X = r_1 X\Bigl(1 - \frac{X + Y}{K}\Bigr) - \frac{b X Y}{X + Y}, \qquad \dot Y = r_2 Y\Bigl(1 - \frac{X + Y}{K}\Bigr) + \frac{b X Y}{X + Y} - a Y,$$

with $r_1, r_2, b, a, K > 0$ and $X(0), Y(0) > 0$. With $x = X/K$, $y = Y/K$, $\tau = r_1 t$ and $\beta = b/r_1$, $\gamma = r_2/r_1$, $\delta = a/r_1$, and with $'$ denoting $d/d\tau$:

$$x' = x(1 - x - y) - \frac{\beta x y}{x + y}, \qquad y' = \gamma y(1 - x - y) + \frac{\beta x y}{x + y} - \delta y .$$

A Dulac function is a function $D(x, y)$ on the open positive quadrant ($x > 0$, $y > 0$) such that the divergence of the field $(D\,x', D\,y')$ keeps one sign there and is not identically zero. By the Bendixson–Dulac criterion, such a function excludes closed orbits in that region.

**Lemma.** For all positive $\beta, \gamma, \delta$: There are no closed orbits: $D(x, y) = 1/(xy)$ is a Dulac function.

## Expansion

Since there are no cycles and $\Omega = \{ x, y \ge 0,\ x + y \le 1 \}$ is absorbing, the Poincaré–Bendixson theorem reduces the global dynamics to the equilibria and their separatrices.

## Sources

- A. S. Novozhilov, F. S. Berezovskaya, E. V. Koonin, G. P. Karev, "Mathematical modeling of tumor therapy with oncolytic viruses: regimes with complete tumor elimination within the framework of deterministic models", Biology Direct 1 (2006) 6, Lemma 3, <https://doi.org/10.1186/1745-6150-1-6> (PMC1403749).
