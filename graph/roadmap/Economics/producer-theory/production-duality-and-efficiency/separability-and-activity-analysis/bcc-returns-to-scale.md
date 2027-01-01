# Banker-Charnes-Cooper returns to scale

Adding a convexity constraint to DEA measures pure technical efficiency under variable returns. Constant-returns efficiency factors into pure technical and scale efficiency, and, at a radially efficient unit whose optimal free intercept in the multiplier program is unique, the sign of this intercept identifies local returns to scale.

**Setting.** Data as in the CCR model with strictly positive inputs and outputs. The BCC envelopment and multiplier programs for unit $o$ are

$$
\theta_V=\min\{\theta:X\lambda\le\theta x_o,\ Y\lambda\ge y_o,\ \textstyle\sum_j\lambda_j=1,\ \lambda\ge 0\},
$$

$$
\max\{u\cdot y_o-u_0:v\cdot x_o=1,\ u\cdot y_j-v\cdot x_j-u_0\le 0\ \forall j,\ u,v\ge 0,\ u_0\in\mathbb{R}\}.
$$

Let $\theta_C$ be the CCR value.

**Theorem (Banker, Charnes and Cooper 1984).**

1. Both programs have the common value $\theta_V$, and $0<\theta_C\le\theta_V\le 1$.
2. Scale efficiency $SE=\theta_C/\theta_V\in(0,1]$ satisfies $\theta_C=\theta_V\cdot SE$, and $SE=1$ iff the radial projection $(\theta_Vx_o,y_o)$ lies on the radial constant-returns frontier, that is, its inputs cannot be contracted proportionally within the constant-returns technology; slacks in single inputs or outputs may remain.
3. For a unit with $\theta_V=1$ whose optimal intercept $u_0^*$ is unique, returns to scale are increasing if $u_0^*<0$, constant if $u_0^*=0$ and decreasing if $u_0^*>0$, with the sign convention of the multiplier program above. Without uniqueness the sign of one optimal intercept does not classify returns to scale.

## Expansion

- The two programs are LP duals, and $T_V\subseteq T_C$ gives $\theta_C\le\theta_V$.
- The scale factorization is the definition of $SE$ together with the bounds in (1).
- At an efficient unit, the hyperplane $u\cdot y-v\cdot x=u_0$ supports $T_V$; scaling the unit by $t$ moves its hyperplane value by $u_0(t-1)$, which gives the sign test.

## Depends on

- [Charnes-Cooper-Rhodes DEA duality](ccr-dea-duality.md)
- [Linear activity analysis and DEA technology](activity-analysis-dea-technology.md)

## Proof depends on

- [Charnes-Cooper-Rhodes DEA duality](ccr-dea-duality.md)

## Sources

- Banker, Charnes and Cooper (1984), Some models for estimating technical and scale inefficiencies in data envelopment analysis, Management Science 30(9), 1078-1092: [doi:10.1287/mnsc.30.9.1078](https://doi.org/10.1287/mnsc.30.9.1078)
