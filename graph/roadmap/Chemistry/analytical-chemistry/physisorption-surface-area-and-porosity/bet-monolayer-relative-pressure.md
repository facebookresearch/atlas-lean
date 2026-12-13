# BET monolayer relative pressure

On the [BET model isotherm](bet-isotherm.md) with $n_m > 0$ and $C > 0$, the amount adsorbed equals the monolayer capacity, on $0 < x < 1$, exactly at the relative pressure $x_m = 1/(1+\sqrt{C})$.

Let $n(x) = n_mCx/((1-x)(1-x+Cx))$ with $n_m > 0$ and $C > 0$. Then for $0 < x < 1$,

$$
n(x) = n_m \iff x = \frac{1}{1+\sqrt{C}} .
$$

## Context

Undergraduate level.

## Sources

- M. Thommes, K. Kaneko, A. V. Neimark, J. P. Olivier, F. Rodriguez-Reinoso, J. Rouquerol and K. S. W. Sing, "Physisorption of gases, with special reference to the evaluation of surface area and pore size distribution (IUPAC Technical Report)", *Pure and Applied Chemistry* 87, 1051–1069 (2015), [doi.org](https://doi.org/10.1515/pac-2014-1117), Section 5.1.1, Eqn (4).
- E. Bell, D. Morris, M. A. Sadeghi and J. Gostick, "BEaTmap: Simplified Rigorous BET Analysis of Isothermal Adsorption Data", *Journal of Open Research Software* (2024), [doi.org](https://doi.org/10.5334/jors.403), consistency criterion 4, which solves their Eq. (1) for $P/P_o$ at $n = n_m$; the closed form $1/(1+\sqrt{C})$ is that solution, derived here.
