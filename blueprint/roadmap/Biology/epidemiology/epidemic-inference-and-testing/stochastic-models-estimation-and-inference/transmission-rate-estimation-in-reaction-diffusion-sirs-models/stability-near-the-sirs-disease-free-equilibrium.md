# Stability near the SIRS disease-free equilibrium

This page is about the reaction–diffusion SIRS model with a constant infection rate. It asks under which condition on the rates the solutions of the spatial model stay close to the disease-free equilibrium of the spatially homogeneous model, in the sense of a Turing instability analysis.

**Model.** Let $\Omega \subset \mathbb{R}^2$ be a bounded Lipschitz domain, $Q = (0,T)\times\Omega$, and let $y_1, y_2, y_3$ be the densities of susceptible, infected and recovered hosts with total density $y = y_1 + y_2 + y_3$. With positive diffusion coefficients $d_i$, birth/death rate $\mu$, recovery rate $\gamma$, loss-of-immunity rate $\kappa$ and an infection rate $\beta$, here a positive constant,

$$\partial_t y_1 - d_1\Delta y_1 = \mu(y - y_1) - \beta\frac{y_1 y_2}{y} + \kappa y_3, \qquad \partial_t y_2 - d_2\Delta y_2 = \beta\frac{y_1 y_2}{y} - (\gamma + \mu) y_2, \qquad \partial_t y_3 - d_3\Delta y_3 = \gamma y_2 - (\kappa + \mu) y_3,$$

with homogeneous Neumann (no-flux) boundary conditions. Write $Y = (y_1,y_2,y_3)$, $F = (f_1,f_2,f_3)$ for the reaction terms (the right-hand sides above) and $D = \operatorname{diag}(d_1,d_2,d_3)$.

**Disease-free equilibrium.** The spatially homogeneous system $\partial_t Y = F(Y)$ has the disease-free equilibrium $Y^D = (y_0, 0, 0)$, where $y_0 = y(0,x)$ is the total initial density, taken constant in $x$.

**Stability.** Let $0 = \lambda_0 \le \lambda_1 \le \dots$ be the eigenvalues of $-\Delta$ on $\Omega$ with Neumann boundary conditions. The error $Z = Y - Y^D$ obeys the linearization $\partial_t Z - D\Delta Z = \partial_Y F(Y^D)Z$ with Neumann conditions, and its coefficient $s_l$ on the $l$-th eigenfunction solves $\dot s_l = A_l s_l$ with $A_l = -\lambda_l D + \partial_Y F(Y^D)$. Solutions are called stable near $Y^D$ when all eigenvalues of every $A_l$ have nonpositive real part, so that the solutions of the spatial model stay close to $Y^D$ in the long run.

**Lemma.** For constant $\beta$, solutions remain stable near the disease-free equilibrium when $\beta/(\gamma + \mu) < 1$.

## Depends on

- [Solution of the Kermack–McKendrick SIR system](../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)

## Proof depends on

None.

## Expansion

At the disease-free equilibrium the linearization is block triangular, so the mode of the Neumann eigenvalue $\lambda_k$ has eigenvalues $-\mu - d_1\lambda_k$, $\beta - (\gamma + \mu) - d_2\lambda_k$ and $-(\kappa + \mu) - d_3\lambda_k$, and stability is decided by the spatially constant mode, where the infected equation has growth rate $\beta - (\gamma + \mu)$.

## Sources

- Karunia Putra Wijaya, "Estimation of time-space-varying parameters in dengue epidemic models", Communication in Biomathematical Sciences 1 (2017), 13, <https://doi.org/10.5614/cbms.2017.1.1.2>. Published version of arXiv:1711.04341, cited next; locators there refer to the arXiv version.
- Karunia Putra Wijaya, Thomas Goetz, "Estimation of time-space-varying parameters in dengue epidemic models", arXiv (2017). Lemma 3.3. <https://doi.org/10.48550/arXiv.1711.04341>
