# Virotherapy model: local type of A1

This page concerns the rescaled ratio-dependent model of oncolytic virus therapy of a tumour. It asks for the local type of the virus-free equilibrium, where the tumour is at its carrying capacity and has no infected cells.

**Setting.** Let $X(t)$ and $Y(t)$ be the numbers of uninfected and virus-infected tumour cells. Both grow logistically with a shared carrying capacity $K$, and $r_1$ and $r_2$ are the maximum per capita growth rates of uninfected and infected cells. Infection follows a ratio-dependent (frequency-dependent) law with transmission rate $b$, and the virus kills infected cells at rate $a$:

$$\dot X = r_1 X\Bigl(1 - \frac{X + Y}{K}\Bigr) - \frac{b X Y}{X + Y}, \qquad \dot Y = r_2 Y\Bigl(1 - \frac{X + Y}{K}\Bigr) + \frac{b X Y}{X + Y} - a Y,$$

with $r_1, r_2, b, a, K > 0$ and $X(0), Y(0) > 0$. With $x = X/K$, $y = Y/K$, $\tau = r_1 t$ and $\beta = b/r_1$, $\gamma = r_2/r_1$, $\delta = a/r_1$, and with $'$ denoting $d/d\tau$:

$$x' = x(1 - x - y) - \frac{\beta x y}{x + y}, \qquad y' = \gamma y(1 - x - y) + \frac{\beta x y}{x + y} - \delta y .$$

The point $A_1 = (1, 0)$ is an equilibrium of this system.

**Proposition.** The equilibrium $A_1 = (1, 0)$ is a stable node if $\delta > \beta$ and a saddle if $\delta < \beta$.

## Expansion

Near $A_1$ the infected equation linearizes to $y' \approx (\beta - \delta) y$, so infection invades a virus-free tumour exactly when the scaled infection rate exceeds the scaled cytotoxicity.

## Sources

- A. S. Novozhilov, F. S. Berezovskaya, E. V. Koonin, G. P. Karev, "Mathematical modeling of tumor therapy with oncolytic viruses: regimes with complete tumor elimination within the framework of deterministic models", Biology Direct 1 (2006) 6, Proposition 1, <https://doi.org/10.1186/1745-6150-1-6> (PMC1403749).
