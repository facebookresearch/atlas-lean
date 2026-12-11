# Stratonovich steady velocity in a tilted periodic potential

For an overdamped Brownian particle in a smooth $L$-periodic potential $U$ subject to a constant force $F \in \mathbb{R}$, the unique periodic stationary state yields the exact Stratonovich closed-form drift velocity $v(F) = L J(F)$, which has the same sign as $F$ and vanishes if and only if $F = 0$.

**Setting.** Consider the overdamped Smoluchowski equation with period $L > 0$, $\gamma > 0$, $T > 0$, $\beta = (k_B T)^{-1}$, $D = (\beta\gamma)^{-1}$, smooth $L$-periodic $U \in C^2(\mathbb{R})$, constant load $F \in \mathbb{R}$, and tilted potential $\tilde{U}(x) = U(x) - F x$.

**Theorem (Stratonovich steady-state current).** For every $F \in \mathbb{R}$, there exists a unique $L$-periodic normalized stationary density $P_F \in C^1(\mathbb{R})$, and its constant probability current $J(F)$ and mean velocity $v(F) = L J(F)$ satisfy

$$J(F) = \frac{D \bigl(1 - e^{-\beta F L}\bigr)}{\displaystyle \int_0^L e^{-\beta \tilde{U}(x)} \left(\int_x^{x+L} e^{\beta \tilde{U}(y)}\, dy\right) dx}.$$

The double integral in the denominator is strictly positive for every $F \in \mathbb{R}$. Consequently, $\operatorname{sgn}(v(F)) = \operatorname{sgn}(F)$, with $v(0) = 0$; in the flat-potential limit $U \equiv \text{const}$ ($\tilde{U}(x) = -F x$, $F \ne 0$), the inner integral equals $e^{-\beta F x}(1 - e^{-\beta F L}) / (\beta F)$, so the denominator equals $L(1 - e^{-\beta F L}) / (\beta F)$ and $v(F) = L J(F) = D\beta F = F / \gamma$.

## Depends on

- [Overdamped Smoluchowski equation in a periodic potential](overdamped-smoluchowski-equation-in-periodic-potential.md)

## Proof depends on

- [Overdamped Smoluchowski equation in a periodic potential](overdamped-smoluchowski-equation-in-periodic-potential.md)
- [Zero steady current at thermal equilibrium](zero-current-at-thermal-equilibrium.md)

## Sources

- H. Risken, *The Fokker-Planck Equation: Methods of Solution and Applications*, 2nd ed., Springer (1989; 2nd printing 1996), Ch. 11, §11.2 (steady current in a tilted periodic potential). <https://doi.org/10.1007/978-3-642-61544-3>
- P. Reimann, "Brownian motors: noisy transport far from equilibrium", *Physics Reports* 361(2–4) (2002), 57–265, Sec. 2.5, Eqs. (2.36)–(2.38) (Stratonovich tilted-potential formula). <https://doi.org/10.1016/S0370-1573(01)00081-3>
