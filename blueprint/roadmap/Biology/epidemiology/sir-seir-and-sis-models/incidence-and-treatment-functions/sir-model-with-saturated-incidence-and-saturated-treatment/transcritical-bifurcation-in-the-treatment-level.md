# Transcritical bifurcation in the treatment level for the SIR model with saturated incidence and treatment

This page is about an SIR model with saturated incidence, saturated treatment and constant vaccination and treatment levels. It asks how the disease-free equilibrium changes as the treatment level is varied, and at which value of that level a bifurcation takes place.

**Model.** With constant recruitment $A > 0$, natural death $d > 0$, disease death $\delta \ge 0$, natural recovery $\gamma \ge 0$, transmission rate $\beta > 0$, inhibitory factor $\alpha \ge 0$, cure rate $r > 0$, treatment-saturation parameter $b \ge 0$, and constant vaccination and treatment levels $u_1, u_2 \in [0,1]$, consider

$$
\begin{aligned}
\frac{dS}{dt} &= A - \frac{\beta SI}{1+\alpha I} - dS - u_1S, \\
\frac{dI}{dt} &= \frac{\beta SI}{1+\alpha I} - (d+\delta+\gamma)I - \frac{ru_2I}{1+bu_2I}, \\
\frac{dR}{dt} &= \frac{ru_2I}{1+bu_2I} + \gamma I + u_1S - dR.
\end{aligned}
$$

The disease-free equilibrium is $A_1 = \left(\frac{A}{d+u_1}, 0, \frac{u_1A}{d(d+u_1)}\right)$. It is an equilibrium for every value of $u_2$. Write $D = d + \delta + \gamma$.

**Bifurcation parameter.** All parameters other than $u_2$ are fixed, and the treatment level $u_2$ is treated as a real parameter near the value

$$
u_2^0 = \frac{\beta A}{r(d+u_1)} - \frac{D}{r}.
$$

At $u_2 = u_2^0$ the Jacobian of the system at $A_1$ has the simple eigenvalue $0$ and the eigenvalues $-(d+u_1)$ and $-d$. The condition $\beta A > (d+u_1)D$ makes $u_2^0 > 0$. The value $u_2^0$ lies in the model's range of treatment levels when also $u_2^0 < 1$.

**Transcritical bifurcation.** In the sense of Sotomayor's theorem, "a transcritical bifurcation occurs at $A_1$ as $u_2$ passes through $u_2^0$" means the following. There are a neighbourhood $U$ of $A_1$ in $\mathbb{R}^3$, a number $\varepsilon > 0$ and a smooth curve $u_2 \mapsto E(u_2)$ of equilibria with $E(u_2^0) = A_1$, such that for every $u_2$ with $|u_2 - u_2^0| < \varepsilon$ the equilibria of the system in $U$ are exactly $A_1$ and $E(u_2)$. The curve crosses $A_1$ transversally, so $E(u_2) \ne A_1$ for $u_2 \ne u_2^0$, and $A_1$ and $E(u_2)$ exchange stability as $u_2$ passes through $u_2^0$.

**Theorem.** Suppose $rb(d+u_1)^2(u_2^0)^2 \ne \beta A\{\beta + \alpha(d+u_1)\}$, or equivalently $(D + ru_2^0)\{\beta + \alpha(d+u_1)\} \ne (d+u_1)rb(u_2^0)^2$. If $\beta A > (d+u_1)D$, a transcritical bifurcation occurs at $A_1$ as the treatment level $u_2$ passes through $u_2^0 = \frac{\beta A}{r(d+u_1)} - \frac{D}{r}$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write $f(S,I,R;u_2)$ for the right-hand side of the system. At $(A_1, u_2^0)$, a right null vector of the Jacobian is $V = \left(1, -\frac{(d+u_1)^2}{\beta A}, \frac{(d+\delta)(d+u_1)^2}{\beta A d} - 1\right)^T$ and a left null vector is $W = (0,1,0)^T$. Sotomayor's conditions are $W^T f_{u_2} = 0$, which holds because $f_{u_2}$ vanishes at $I = 0$, then $W^T (Df_{u_2} V) = \frac{r(d+u_1)^2}{\beta A} \ne 0$, and

$$
W^T D^2 f(V,V) = 2(d+u_1)^2\left(\frac{rb(u_2^0)^2(d+u_1)^2}{\beta^2A^2} - \frac{\beta + \alpha(d+u_1)}{\beta A}\right) \ne 0.
$$

The last quantity is nonzero exactly under the first hypothesis of the theorem. The source asserts this nondegeneracy without stating it as a hypothesis. When it fails, the quadratic coefficient vanishes and Sotomayor's theorem does not apply.

## Sources

- Jayanta Kumar Ghosh, Uttam Ghosh, M. H. A. Biswas and Susmita Sarkar, "Qualitative Analysis and Optimal Control Strategy of an SIR Model with Saturated Incidence and Treatment", arXiv:1807.05954 (2018), Section 4, Theorem 4, <https://doi.org/10.48550/arXiv.1807.05954>. Published version: Differential Equations and Dynamical Systems 31(1) (2023), 53–67, <https://doi.org/10.1007/s12591-019-00486-8>; the locator above refers to the arXiv version.
