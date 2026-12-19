# Charnes-Cooper-Rhodes DEA duality

The best ratio of weighted outputs to weighted inputs that a unit can achieve, subject to no unit exceeding one, equals the optimum of a linear multiplier program and of its dual envelopment program, which is Farrell radial input efficiency under constant returns.

**Setting.** Units $j=1,\dots,n$ have inputs $x_j\in\mathbb{R}^p_{++}$ and outputs $y_j\in\mathbb{R}^q_{++}$; let $X$, $Y$ be the data matrices and $o$ the evaluated unit. The CCR ratio problem is

$$
h_o=\max\left\{\frac{u\cdot y_o}{v\cdot x_o}:u\ge 0,\ v\ge 0,\ v\neq 0,\ \frac{u\cdot y_j}{v\cdot x_j}\le 1\ \forall j\right\}.
$$

**Theorem (Charnes, Cooper and Rhodes 1978).** $h_o$ equals the value of the multiplier program

$$
\max\{u\cdot y_o:v\cdot x_o=1,\ u\cdot y_j-v\cdot x_j\le 0\ \forall j,\ u,v\ge 0\},
$$

and of the envelopment program

$$
\theta_o^*=\min\{\theta:X\lambda\le\theta x_o,\ Y\lambda\ge y_o,\ \lambda\ge 0\}.
$$

Moreover $0<\theta_o^*\le 1$ and $\theta_o^*=\min\{\theta:(\theta x_o,y_o)\in T_C\}=1/D_i(y_o,x_o)$ relative to the constant-returns technology $T_C$.

## Expansion

- Positive data make every denominator $v\cdot x_j$ positive for $v\ge 0$, $v\neq 0$, and the Charnes-Cooper scaling $v\cdot x_o=1$ turns the ratio problem into the multiplier program.
- The envelopment program is the linear programming dual of the multiplier program; both are feasible and bounded, so strong duality applies.
- The constraints of the envelopment program describe $(\theta x_o,y_o)\in T_C$, giving the distance-function interpretation.

## Depends on

- [Linear activity analysis and DEA technology](activity-analysis-dea-technology.md)
- [Shephard input and output distance functions](../production-and-profit-duality/shephard-distance-functions.md)

## Proof depends on

None.

## Sources

- Charnes, Cooper and Rhodes (1978), Measuring the efficiency of decision making units, European Journal of Operational Research 2(6), 429-444: [doi:10.1016/0377-2217(78)90138-8](https://doi.org/10.1016/0377-2217(78)90138-8)
