# Virotherapy model: Omega is invariant, attracting

This page concerns the rescaled ratio-dependent model of oncolytic virus therapy of a tumour. It asks how trajectories of the model behave with respect to the triangle of states whose total scaled tumour size is at most one.

**Setting.** Let $X(t)$ and $Y(t)$ be the numbers of uninfected and virus-infected tumour cells. Both grow logistically with a shared carrying capacity $K$, and $r_1$ and $r_2$ are the maximum per capita growth rates of uninfected and infected cells. Infection follows a ratio-dependent (frequency-dependent) law with transmission rate $b$, and the virus kills infected cells at rate $a$:

$$\dot X = r_1 X\Bigl(1 - \frac{X + Y}{K}\Bigr) - \frac{b X Y}{X + Y}, \qquad \dot Y = r_2 Y\Bigl(1 - \frac{X + Y}{K}\Bigr) + \frac{b X Y}{X + Y} - a Y,$$

with $r_1, r_2, b, a, K > 0$ and $X(0), Y(0) > 0$. With $x = X/K$, $y = Y/K$, $\tau = r_1 t$ and $\beta = b/r_1$, $\gamma = r_2/r_1$, $\delta = a/r_1$, and with $'$ denoting $d/d\tau$:

$$x' = x(1 - x - y) - \frac{\beta x y}{x + y}, \qquad y' = \gamma y(1 - x - y) + \frac{\beta x y}{x + y} - \delta y .$$

Let $\Omega = \{ x, y \ge 0,\ x + y \le 1 \}$ be the triangle, and let the open positive quadrant be the set of points with $x > 0$ and $y > 0$. The set $\Omega$ is positively invariant when every trajectory that starts in $\Omega$ stays in $\Omega$ for all $\tau \ge 0$. For a point $p$ of the plane, $\operatorname{dist}(p, \Omega)$ is the Euclidean distance from $p$ to the nearest point of $\Omega$.

**Lemma.** For all positive $\beta, \gamma, \delta$, the triangle $\Omega$ is positively invariant and every trajectory $(x(\tau), y(\tau))$ that starts in the open positive quadrant is attracted to $\Omega$, that is, $\operatorname{dist}((x(\tau), y(\tau)), \Omega) \to 0$ as $\tau \to \infty$.

## Sources

- A. S. Novozhilov, F. S. Berezovskaya, E. V. Koonin, G. P. Karev, "Mathematical modeling of tumor therapy with oncolytic viruses: regimes with complete tumor elimination within the framework of deterministic models", Biology Direct 1 (2006) 6, Lemma 2 and the remark around it (Omega is positive invariant and attractive), <https://doi.org/10.1186/1745-6150-1-6> (PMC1403749).
