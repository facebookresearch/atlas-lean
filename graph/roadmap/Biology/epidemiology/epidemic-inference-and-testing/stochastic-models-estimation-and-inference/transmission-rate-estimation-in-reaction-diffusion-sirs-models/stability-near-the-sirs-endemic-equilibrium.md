# Stability near the SIRS endemic equilibrium

This page is about the reaction–diffusion SIRS model with a constant infection rate. It asks under which condition on the rates the solutions of the spatial model stay close to the endemic equilibrium of the spatially homogeneous model, in the sense of a Turing instability analysis.

**Model.** Let $\Omega \subset \mathbb{R}^2$ be a bounded Lipschitz domain, $Q = (0,T)\times\Omega$, and let $y_1, y_2, y_3$ be the densities of susceptible, infected and recovered hosts with total density $y = y_1 + y_2 + y_3$. With positive diffusion coefficients $d_i$, birth/death rate $\mu$, recovery rate $\gamma$, loss-of-immunity rate $\kappa$ and an infection rate $\beta$, here a positive constant,

$$\partial_t y_1 - d_1\Delta y_1 = \mu(y - y_1) - \beta\frac{y_1 y_2}{y} + \kappa y_3, \qquad \partial_t y_2 - d_2\Delta y_2 = \beta\frac{y_1 y_2}{y} - (\gamma + \mu) y_2, \qquad \partial_t y_3 - d_3\Delta y_3 = \gamma y_2 - (\kappa + \mu) y_3,$$

with homogeneous Neumann (no-flux) boundary conditions. Write $Y = (y_1,y_2,y_3)$, $F = (f_1,f_2,f_3)$ for the reaction terms (the right-hand sides above) and $D = \operatorname{diag}(d_1,d_2,d_3)$.

**Endemic equilibrium.** Let $y_0 = y(0,x)$ be the total initial density, taken constant in $x$. The spatially homogeneous system $\partial_t Y = F(Y)$ has the endemic equilibrium

$$Y^E = \Big(y_0\frac{\gamma+\mu}{\beta},\ y_0\frac{(\kappa+\mu)(\beta-\gamma-\mu)}{\beta(\gamma+\mu+\kappa)},\ y_0\frac{\gamma(\beta-\gamma-\mu)}{\beta(\gamma+\mu+\kappa)}\Big).$$

**Stability.** Let $0 = \lambda_0 \le \lambda_1 \le \dots$ be the eigenvalues of $-\Delta$ on $\Omega$ with Neumann boundary conditions. The error $Z = Y - Y^E$ obeys the linearization $\partial_t Z - D\Delta Z = \partial_Y F(Y^E)Z$ with Neumann conditions, and its coefficient $s_l$ on the $l$-th eigenfunction solves $\dot s_l = A_l s_l$ with $A_l = -\lambda_l D + \partial_Y F(Y^E)$. Solutions are called stable near $Y^E$ when all eigenvalues of every $A_l$ have nonpositive real part, so that the solutions of the spatial model stay close to $Y^E$ in the long run.

**Lemma.** Assume the source's Section 3.1 standing assumptions: constant parameters, initial data at least $C^2$ on $\bar\Omega$, and a classical solution on $(0,\infty)$. For constant $\beta$, solutions remain stable near the endemic equilibrium when $\beta/(\gamma + \mu) > 1$.

## Depends on

- [Solution of the Kermack–McKendrick SIR system](../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)

## Proof depends on

None.

## Sources

- Karunia Putra Wijaya, "Estimation of time-space-varying parameters in dengue epidemic models", Communication in Biomathematical Sciences 1 (2017), 13, <https://doi.org/10.5614/cbms.2017.1.1.2>. Published version of arXiv:1711.04341, cited next; locators there refer to the arXiv version.
- Karunia Putra Wijaya, Thomas Goetz, "Estimation of time-space-varying parameters in dengue epidemic models", arXiv (2017). Section 2 (model and estimation problem), Section 3.1 (standing assumptions), Lemma 3.4. <https://doi.org/10.48550/arXiv.1711.04341>
